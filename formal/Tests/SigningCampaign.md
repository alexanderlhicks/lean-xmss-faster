# Key generation and signing campaign

Seed 20261215: 8 pruned keys of one or two aligned 1024-leaf blocks (the first key starts at
index 0, the second ends at the top of the index space), 6 messages each (53 signing
requests, including wrong-length messages and indices outside the range), and reduced-tree key generation
at heights 0, 3, 7, 10. Each row counts the outputs that took part in a comparison.
The Lean runners sign only for keys whose range ends below 2^20 (they take the stored levels in every
request) and only at indices the specification knows; leanVM's ABI takes no index from 2^32 up. A `verify`
row counts the fresh signatures that verifier had to accept. A mismatch fails the campaign.

| Comparison | Count |
| --- | ---: |
| prunedKeygen/leanVM | 8 |
| prunedKeygen/python | 8 |
| reducedKeygen/fast | 4 |
| reducedKeygen/python | 4 |
| reducedKeygen/reference | 3 |
| refusals | 5 |
| sign/fast | 28 |
| sign/leanVM | 52 |
| sign/python | 53 |
| sign/reference | 4 |
| verify/fast | 48 |
| verify/leanVM | 48 |
| verify/python | 48 |
| verify/reference | 48 |

Mismatches: 0.
