# Key generation and signing campaign

Parameters: 20-byte nodes, 40-byte messages, 2264-byte signatures; leanVM bindings 0.25.0 compared.

Seed 20261215: 8 keys of the specification's key generation, at b = 0, 3, 7, 10, 1, 1, 2, 4, and one key
over the top 1024 leaf indices, 6 messages each (59 signing requests, including
wrong-length messages and leaf indices outside the key). Each row counts the outputs that took part in a
comparison. The Lean runners take no part in the top key, which the specification's key generation does
not make; the reference runner generates keys up to b = 7 and signs the first
1 message(s) of each key. leanVM's ABI takes no leaf index from 2^32 up. A `verify`
row counts the fresh signatures that verifier had to accept. A mismatch fails the campaign.

| Comparison | Count |
| --- | ---: |
| keygen/fast | 8 |
| keygen/leanVM | 9 |
| keygen/python | 9 |
| keygen/reference | 7 |
| refusals | 5 |
| sign/fast | 53 |
| sign/leanVM | 58 |
| sign/python | 59 |
| sign/reference | 8 |
| verify/fast | 54 |
| verify/leanVM | 54 |
| verify/python | 54 |
| verify/reference | 54 |

Mismatches: 0.
