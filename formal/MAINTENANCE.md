# Maintaining the reference, the fast implementation and their checks

## What each check guarantees

| Check | Where it runs | It fails when |
| --- | --- | --- |
| `lake build` | `Formal` workflow, on every push and pull request | <ul><li>a proof breaks</li><li>`StatementsCheck.lean` finds that a headline statement, an implementation or audit equality, a parameter, a domain string, an encoder or the key layout is not the pinned one</li><li>`AxiomsCheck.lean` finds an axiom beyond `propext`, `Classical.choice` and `Quot.sound`</li><li>a `Tests/` known answer differs</li></ul> |
| `scripts/CheckReferenceImports.lean`, `scripts/CheckFastImports.lean`, using the policy in `vendor/hashsig-tools/HashSigTools/Runner/ImportPolicy.lean` | `Formal` | <ul><li>a runner imports a module outside its allowed graph</li><li>a runner links an `@[extern]` or `@[implemented_by]` override, other than Lean's generated constructor index</li><li>the reference runner links a `@[csimp]` substitution</li></ul> |
| `Tests/ReferenceRunnerCalls.lean`, `Tests/FastRunnerCalls.lean`, `Tests/Csimp.lean` | `Formal` (`lake build`) | the fast runner loses its buffer decoder or verifier, the reference reaches either, a runner reaches the other runner's Keccak permutation, or an `@[csimp]` substitution in `Fast/Csimp.lean` does not take effect or no longer replaces the reference expression it names |
| `python3 -m hashsig_tools.linkcheck ref fast fast-native` | `Formal` | an executable contains a symbol defined by an archive outside the Lean toolchain |
| `scripts/check_audit_copy.py` | `Formal` | `Audit/Pin3b90ffe/` is no longer upstream's text at `3b90ffe` |
| `Tests/Hex.lean` | `Formal` (`lake build`) | decoding or verification of a parsed `verify` or `verifyMany` request loses its proof of agreement with the reference, including errors, or the proof uses an unexpected axiom |
| `scripts/check_verify_protocol.py` and `--runner fast-native` | `Formal` | compiled replies differ from `ref` on valid or malformed verification requests |
| `scripts/check_runners.py` on `Tests/VerificationCorpus.jsonl`, `SigningCorpus.jsonl`, `SigningSearches.jsonl` and `RetainedLevels.jsonl` | `Formal` | either native runner gives a different answer from the fixtures, which `scripts/make_fixtures.py` computes with `evm/xmss.py` |
| `scripts/check_signing_cache.py` and `--runner fast-native` | `Formal` | `--cache-block`, `--parallel` or both give a different signature or attempt count from the ordinary runner across block, key and parameter changes, exhausted and exactly sufficient budgets on a cache miss, a short seed and a key of height 3, or `--parallel` key generation differs at heights 3 and 9–11, or the `--parallel` randomizer search differs from `Tests/SigningSearches.jsonl` or from the serial search at task and window boundaries and across the counter wraparound |
| `scripts/check_runners.py --runner fast --runner fast-native Tests/RetainedLevels.jsonl` | `Formal` | the retained upper levels of a height-11 key differ from `evm/xmss.py`'s |
| `benchVerify` and `benchVerify-native` on `Tests/VerificationCorpus.jsonl` | `Formal` | a list or buffer check fails, ordered batches disagree with the fixtures or per-lane mutations, or compression differs at the layout boundaries. Timing is informational |
| `benchVerify --parents` and `benchVerify-native --parents` | `Formal` | the batched Merkle levels of a signing block differ from the scalar control |
| `benchVerify --block` and `benchVerify-native --block` | `Formal` | the shared-input leaf source, or the retained, parallel or single-path block tree, differs from the general block builder |
| `benchVerify --leaves` and `benchVerify-native --leaves` | `Formal` | eight-leaf WOTS generation, with or without the per-block templates, differs from leaf-by-leaf generation |
| `scripts/fuzz_sign.py`, `scripts/fuzz_verify.py` | `Formal differential campaign`: nightly with the date as the seed, by hand with any seed, and a short run on pull requests that change the campaign | <ul><li>fast Lean, the reference runner, `evm/xmss.py` and leanVM bindings 0.25.0 disagree on a public key, a secret key, a signature, a refusal or a verdict</li><li>a verifier exit is never reached</li></ul> |
| `benchVerify --check` | by hand, on an idle core pinned with `taskset` | individual list or buffer verification exceeds seven times the time of 126 scalar permutations. Hosted runners are too noisy for it |
| Solidity comparison (`fuzz_verify.py --solidity`) | by hand: needs Foundry and solc 0.8.39 | the EVM verifier disagrees on a typed-ABI case |

A green `Formal` run means the proofs, pins, guards and replays passed. It says nothing about the
throughput gate or the Solidity comparison: run those by hand before a release.

## Rules

- **The reference defines the scheme.** `Scheme/Core/Reference.lean` stays first-order and readable.
  Optimizations go in `Fast/`, with a proof in `Proof/Fast/`, never as hooks in the reference.
- **Changing what the reference computes is a protocol change.** `Audit/Migration.lean` and the value
  pins in `StatementsCheck.lean` fail on purpose. Update the pins and the README in the same change, and
  say why in the commit message.
- **Never edit `Audit/Pin3b90ffe/`.** It is upstream's text at the pinned commit. A new pin gets a new
  `Audit/Pin<commit>/` copy.
- **A clearer reference must compute the same thing.** If you change a definition in the reference
  without changing what it computes, `Audit/Migration.lean` must keep building, with its statements as
  pinned.
- **No unchecked overrides.** Do not use `@[extern]`, `@[implemented_by]` or `native_decide` anywhere
  either runner imports. `@[csimp]` is allowed only in `Fast/Csimp.lean`,
  which neither runner imports, for same-type equalities with a proof.
- **Build-time switches stay opaque.** A Lean option that the CPU-specific build sets, such as
  `hashsig.eightChains`, may reach code only through an `opaque` constant, and every proof about
  code that reads it must hold for each value. Only `hashsig_tools.native` sets such options, and
  the Fast README must name each module it re-elaborates.
- **Every runner operation has a pinned theorem.** A new operation in `Runner/Protocol.lean` gets an
  end-to-end equality in `Statements/Implementation.lean`, pinned in `StatementsCheck.lean`. List it in `Fast/README.md`.
  If the reference has a function of the same type, add a `@[csimp]` theorem to `Fast/Csimp.lean`
  and a probe to `Tests/Csimp.lean`.
- **Every disagreement becomes a corpus case.** A campaign appends each mismatch to
  `.lake/*-mismatches.jsonl`. Pass a verification mismatch file to `fuzz_verify.py --replay`; a
  signing mismatch records its key seed and message, so rerun `fuzz_sign.py` with the same seed. Once you understand the
  cause, add the case to the corpus under `Tests/`.

## Common tasks

**Change the leanVM comparator version.**

1. Update the release tag, archive name and SHA-256 in `.github/workflows/formal-campaign.yml` and in
   the README's campaign command.
2. Check that the signature format is still the specification's 2,264 bytes, leaf index first.
   `fuzz_sign.py` raises otherwise.
3. Check that `lpq_xmss_secret_key_from_seed_pruned` still builds `evm/xmss.py`'s `keygen_range` key.
4. Run the campaign by hand once.

**Add a parameter set.** Add it to `Scheme/Core/Reference.lean` next to the existing constants. Then
add:

- value pins in `StatementsCheck.lean`;
- fixtures from an independent implementation in `Tests/`;
- campaign coverage.

Without a new audit, the security theorems do not cover the new parameter set, and the README must say
so.

**Change shared code.** The packed Keccak-f and its proof, the sponges, the runner protocol and import
policy, and the Python runner session, campaign and benchmark helpers live in
[`lean-hashsig-tools`](https://github.com/alexanderlhicks/lean-hashsig-tools). This repository and
`lean-sphincs-faster` carry the same pinned copy in `vendor/hashsig-tools`, and `UPSTREAM_REVISION` there names
its commit. Never edit the copy. Change `lean-hashsig-tools` first. Then, from a checkout of it, install
the same commit in both repositories with `python3 scripts/vendor.py <repository>/formal --rev COMMIT`.
Build, run the import checks and replay the corpora in both before committing.
`python3 scripts/vendor.py <repository>/formal --check` reports a copy that differs from its pin.

**Regenerate the leaf schedule.** [Fast/Leaf8Layout.lean](Fast/Leaf8Layout.lean) is generated. After a
change to the shared generator or to the number of chains, run
`PYTHONPATH=vendor/hashsig-tools/python python3 -m hashsig_tools.leaf8_layout --chains 80 --namespace leanXMSS.Fast.LeafBatch Fast/Leaf8Layout.lean`
in `formal/` and rebuild `Proof.Fast.LeafBatch`, whose kernel check covers the new schedule.

**Add a scheme implementation.** A new repository vendors the same copy and follows the same layout:

- a readable reference in `Scheme/Core/`;
- a fast implementation in `Fast/`, with its equality proofs in `Proof/Fast/`;
- runners that speak `HashSigTools.Runner.Protocol`;
- import checks that call `HashSigTools.Runner.ImportPolicy`;
- a `Fast/README.md` listing each runner operation's equality, a `Fast/Csimp.lean` that states them as `@[csimp]` theorems, and the compiled-call tests in `Tests/`;
- a campaign built on `hashsig_tools.campaign` that supplies the scheme's mutations, exit labels and
  comparators.

## How far the comparators are independent

The campaign treats `evm/xmss.py` and leanVM as independent implementations:

- `xmss.py` is the protocol authors' Python. It is independent of the Lean code, but not of the authors.
- leanVM bindings 0.25.0 are the release-matched Rust implementation.

The specification's key generation `keygen S b` prunes the key to the leaf indices below 2^b: P binds
the range and surrogates stand in for the subtrees outside it. Python's `keygen_range(S, 0, 2^b - 1)`
and leanVM's `lpq_xmss_secret_key_from_seed_pruned(S, 0, 2^b - 1)` build the same key, so the campaign
compares:

- **Keys.** The public keys of all four, and the runners' secret keys with the one Python's levels give.
- **Signatures.** Every implementation signs the same requests with its own key, and every verifier
  checks every fresh signature.
- **Top-of-range keys.** Python and leanVM also sign with a key over the top 1024 leaf indices, which
  the specification's key generation cannot build; every verifier checks those signatures.

The key at the full height b = 32 is never compared, because no implementation builds it in
reasonable time.
