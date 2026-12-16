# Verification regions and observed exits

Rows identify the mutation. Columns count the exit reported by the reference runner.
The authentication path is split below height 10 and from height 10 up.
Each regrind keeps the digit sum and changes the digit vector.

| Region | pkLength | index | messageLength | signatureLength | digits | root | accept | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| indexAtLimit | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| indexInRange | 0 | 0 | 0 | 0 | 1365 | 0 | 0 | 1365 |
| indexOutOfRange | 0 | 1365 | 0 | 0 | 0 | 0 | 0 | 1365 |
| indexPastLimit | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| message | 0 | 0 | 0 | 0 | 1365 | 0 | 0 | 1365 |
| messageLength | 0 | 0 | 1366 | 0 | 0 | 0 | 0 | 1366 |
| messageRegrind | 0 | 0 | 0 | 0 | 0 | 50 | 0 | 50 |
| pathLow | 0 | 0 | 0 | 0 | 0 | 1365 | 0 | 1365 |
| pathUpper | 0 | 0 | 0 | 0 | 0 | 1365 | 0 | 1365 |
| pkLength | 1366 | 0 | 0 | 0 | 0 | 0 | 0 | 1366 |
| pkRoot | 0 | 0 | 0 | 0 | 1365 | 0 | 0 | 1365 |
| pkSeed | 0 | 0 | 0 | 0 | 1366 | 0 | 0 | 1366 |
| randomizer | 0 | 0 | 0 | 0 | 1366 | 0 | 0 | 1366 |
| randomizerRegrind | 0 | 0 | 0 | 0 | 0 | 50 | 0 | 50 |
| signatureLength | 0 | 0 | 0 | 1365 | 0 | 0 | 0 | 1365 |
| valid | 0 | 0 | 0 | 0 | 0 | 0 | 50 | 50 |
| wotsChains | 0 | 0 | 0 | 0 | 0 | 1365 | 0 | 1365 |
| **Total** | 1366 | 1367 | 1366 | 1365 | 6827 | 4195 | 50 | 16536 |
