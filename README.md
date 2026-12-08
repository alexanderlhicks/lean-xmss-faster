# leanXMSS

A stateful hash-based signature for Ethereum: one Merkle tree of height 32 over WOTS+C keys, Keccak-256 truncated
to 18 bytes, with a Lean 4 proof of its security.

- Specification: [formal/Scheme/Spec.lean](formal/Scheme/Spec.lean), in Lean 4.
- Proof: [formal/](formal), in Lean 4 (see [formal/README.md](formal/README.md))
- EVM verifier: [evm/](evm), generated with its tests from xmss.py by `evm/gen.py` (`cd evm && forge test` runs them)

The parameters are those of leanVM's `crates/lean_xmss` (leanEthereum/leanVM#1043), whose signatures this
specification reproduces byte for byte.

MIT or Apache-2.0.
