# Maintaining the reference, the fast implementation and their checks

## What each check guarantees

| Check | Where it runs | It fails when |
| --- | --- | --- |
| `lake build` | `Formal` workflow, on every push and pull request | <ul><li>a proof breaks</li><li>`StatementsCheck.lean` finds that a headline statement, an implementation or audit equality, a parameter, a domain string, an encoder or the key layout is not the pinned one</li><li>`AxiomsCheck.lean` finds an axiom beyond `propext`, `Classical.choice` and `Quot.sound`</li><li>a `Tests/` known answer differs</li></ul> |
| `scripts/CheckReferenceImports.lean`, `scripts/CheckFastImports.lean`, using the policy in `vendor/hashsig-tools/HashSigTools/Runner/ImportPolicy.lean` | `Formal` | <ul><li>a runner imports a module outside its allowed graph</li><li>a runner links an `@[extern]` or `@[implemented_by]` override, other than Lean's generated constructor index</li><li>the reference runner links a `@[csimp]` substitution</li></ul> |
| `Tests/ReferenceRunnerCalls.lean`, `Tests/FastRunnerCalls.lean`, `Tests/Csimp.lean` | `Formal` (`lake build`) | a runner's compiled code reaches the other runner's Keccak permutation, or an `@[csimp]` substitution in `Fast/Csimp.lean` does not take effect or no longer replaces the reference expression it names |
| `python3 -m hashsig_tools.linkcheck ref fast fast-native` | `Formal` | an executable contains a symbol defined by an archive outside the Lean toolchain |
| `scripts/check_audit_copy.py` | `Formal` | `Audit/Pin8bb05c9/` is no longer the audited text |
| `scripts/check_runners.py` on `Tests/VerificationCorpus.jsonl`, `SigningCorpus.jsonl` and `SigningSearches.jsonl` | `Formal` | either native runner gives a different answer |
| `scripts/check_signing_cache.py` and `--runner fast-native` | `Formal` | `--cache-block`, `--parallel` or both give a different signature or attempt count from the ordinary runner across block, key and parameter changes, exhausted and exactly sufficient budgets on a cache miss, and a short seed, or `--parallel` key generation differs at heights 9–11, or the `--parallel` randomizer search differs from `Tests/SigningSearches.jsonl` or from the serial search at task and window boundaries and across the counter wraparound |
| `scripts/check_runners.py --runner fast --runner fast-native Tests/RetainedLevels.jsonl` | `Formal` | the retained upper levels of a height-11 key differ from `evm/xmss.py`'s |
| `benchVerify --parents` and `benchVerify-native --parents` | `Formal` | the four-way Merkle levels differ from the scalar control |
| `benchVerify --mixed` and `benchVerify-native --mixed` | `Formal` | the experimental mixed WOTS schedule differs from the default schedule for some combination of group sizes |
| `benchVerify --fused` and `benchVerify-native --fused`, on `Tests/VerificationCorpus.jsonl` | `Formal` | fused WOTS preparation gives different compression blocks or path offset from preparing the ordered endpoints, or verification disagrees with the previous verifier |
| `benchVerify --recovery` and `benchVerify-native --recovery`, on `Tests/VerificationCorpus.jsonl` | `Formal` | WOTS recovery that groups chains while reading differs from reading first and grouping afterwards |
| `benchVerify --recovery` and `benchVerify-native --recovery` | `Formal` | the one-pass signature reader, grouped WOTS recovery (including the fused eight-way kernel), whole-range path reader, paired WOTS reader, authentication path climb, length check or buffer node reader differs from the indexed versions, the packed root comparison misjudges a root, or the three-lane final permutation differs from the full one |
| `benchVerify --weights` and `benchVerify-native --weights`, on `Tests/VerificationCorpus.jsonl` | `Formal` | the early digit-weight check disagrees with the decoded digit sum, or direct message packing disagrees with the list-based digest (including inputs on both sides of the length guard) |
| `benchVerify --root` and `benchVerify-native --root`, on `Tests/VerificationCorpus.jsonl` | `Formal` | keeping the public root packed gives a different digest or verdict from splitting the key as bytes |
| `benchVerify --digest-seed` and `benchVerify-native --digest-seed`, on `Tests/VerificationCorpus.jsonl` | `Formal` | writing the decoded seed into the message digest gives a different digest or verdict from rereading the public key, including on wrong-weight rejections |
| `benchVerify --seed` and `benchVerify-native --seed`, on `Tests/VerificationCorpus.jsonl` | `Formal` | packing the public seed once gives a different header or verdict from packing each header separately |
| `benchVerify --randomizer` and `benchVerify-native --randomizer`, on `Tests/VerificationCorpus.jsonl` | `Formal` | hashing the randomizer in place gives a different digest or verdict from copying it first |
| `benchVerify --digits` and `benchVerify-native --digits`, on `Tests/VerificationCorpus.jsonl` | `Formal` | WOTS preparation from packed digest digits differs from the digit-list version, or rejects a valid signature |
| `benchVerify --wots` and `benchVerify-native --wots`, on `Tests/VerificationCorpus.jsonl` | `Formal` | the paired WOTS reader groups values differently from the per-node reader, or rejects a valid signature |
| `benchVerify --siblings` and `benchVerify-native --siblings`, on `Tests/VerificationCorpus.jsonl` | `Formal` | the whole-range or per-node authentication path reader gives the wrong root, or rejects a valid signature |
| `benchVerify --final` and `benchVerify-native --final`, on `Tests/VerificationCorpus.jsonl` | `Formal` | the full-final-round control path gives the wrong root or rejects a valid signature |
| `benchVerify --paths` and `benchVerify-native --paths`, on `Tests/VerificationCorpus.jsonl` | `Formal` | the packed or node-by-node authentication-path loop gives the wrong root |
| `benchVerify --cached` and `benchVerify-native --cached`, on `Tests/VerificationCorpus.jsonl` | `Formal` | cached verification disagrees with uncached verification, or the cache changes on a hit or a rejection |
| `benchVerify --batch` and `benchVerify-native --batch`, on `Tests/VerificationCorpus.jsonl` | `Formal` | batch verification disagrees with individual verification or the expected verdicts |
| `benchVerify --chains` and `benchVerify-native --chains` | `Formal` | the three-step WOTS chains differ from the general chain schedule |
| `benchVerify --block` and `benchVerify-native --block` | `Formal` | the shared-input leaf source, or the retained or single-path block tree, differs from the four-way block builder |
| `benchVerify --leaves` and `benchVerify-native --leaves` | `Formal` | four- or eight-leaf WOTS generation, with or without the per-block templates, differs from leaf-by-leaf generation |
| `scripts/fuzz_sign.py`, `scripts/fuzz_verify.py` | `Formal differential campaign`: nightly with the date as the seed, by hand with any seed, and a short run on pull requests that change the campaign | <ul><li>fast Lean, the reference runner, `evm/xmss.py` and leanVM bindings 0.23.0 disagree on a pruned or reduced public key, a signature, a refusal or a verdict</li><li>a verifier exit is never reached</li></ul> |
| `benchVerify --check` | by hand, on an idle core pinned with `taskset` | full verification takes more than seven times the 112-permutation floor. Hosted runners are too noisy for it |
| Solidity comparison (`fuzz_verify.py --solidity`) | by hand: needs Foundry and solc 0.8.39 | the EVM verifier disagrees on a typed-ABI case |

A green `Formal` run means the proofs, pins, guards and replays passed. It says nothing about the
throughput gate or the Solidity comparison: run those by hand before a release.

## Rules

- **The reference defines the scheme.** `Scheme/Core/Reference.lean` stays first-order and readable.
  Optimizations go in `Fast/`, with a proof in `Proof/Fast/`, never as hooks in the reference.
- **Changing what the reference computes is a protocol change.** `Audit/Migration.lean` and the value
  pins in `StatementsCheck.lean` fail on purpose. Update the pins and the README in the same change, and
  say why in the commit message.
- **Never edit `Audit/Pin8bb05c9/`.** It is the audited text. A new audit gets a new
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
- **Every disagreement becomes a corpus case.** A campaign appends each mismatch, replayable, to
  `.lake/*-mismatches.jsonl`. Pass that file to `fuzz_verify.py --replay`. Once you understand the
  cause, add the case to the corpus under `Tests/`.

## Common tasks

**Change the leanVM comparator version.**

1. Update the release tag, archive name and SHA-256 in `.github/workflows/formal-campaign.yml` and in
   the README's campaign command.
2. Check that the signature format is still the leaf index in four little-endian bytes followed by
   the 1,890-byte signature. `fuzz_sign.py` raises otherwise.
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
- leanVM bindings 0.23.0 are the release-matched Rust implementation.

Neither builds the specification's full 2^32-leaf key. Both build a pruned key over a range of leaf
indices, in which P binds the range and surrogates stand in for the subtrees outside it. The campaign
therefore covers three things:

- **Pruned keys.** It compares the pruned public keys of Python and leanVM.
- **Reduced trees.** It compares the specification's key generation on reduced trees (`keygenReduced`)
  with Python's tree of the same height.
- **Signatures.** It gives the runners the Python pruned key's stored levels, then compares
  signatures. For a range made of whole aligned 1024-leaf blocks, the specification's signer produces
  exactly the pruned signer's path.

The full 2^32-leaf key is never compared, because no comparator can build it in reasonable time.
