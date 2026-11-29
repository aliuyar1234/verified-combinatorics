# Vertex Folkman numbers

Lean 4.34.0 checks four explicit graphs for three vertex Folkman numbers with its standard library.

| Number | Verified upper bound |
| --- | ---: |
| $F_v(3,3;4)$ | 14 |
| $F_v(3,3,3;4)$ | 51 |
| $F_v(4,4;5)$ | 23 |

The independent cyclic search also produced a kernel-verified 61-vertex circulant, with computational coverage of all smaller circulants.

The 51-vertex construction was reported by Hassan, Radziszowski and Van Overberghe in May 2026. This project reproduces it in Lean. The search for smaller graphs yielded no new general bound. [Paper](https://arxiv.org/abs/2605.16542)

Run `scripts/verify.sh` to check the frozen definitions, source restrictions, kernel proofs and axiom audit. [Results, search coverage and reproduction commands](RESULTS.md)
