# Eight Classical Graph Conjectures in Lean 4

Kernel-checked partial results, certificates and reductions for eight classical graph conjectures. Paper: [`PAPER.pdf`](PAPER.pdf) (source [`PAPER.tex`](PAPER.tex), sections in [`sections/`](sections)).

All eight developments use Lean 4.34.0 with the standard library only and are **checked by a local Lean build**: on 2 December 2026, `lake build --no-build` was up to date, `Verify.lean` reported only `propext`, `Classical.choice` and `Quot.sound`, `leanchecker` replayed each `Solution` module, and the frozen `Defs.lean`/`Targets.lean` matched their baseline commits. None has been submitted to Left to Solve or independently reviewed. None of the eight conjectures is resolved; each folder's README lists what remains open.

| Folder | Conjecture | Strongest Lean result |
| :-- | :-- | :-- |
| [`35-reed-triangle-free`](35-reed-triangle-free) | Reed, triangle-free, Δ ∈ {5, 6} | Brooks' theorem for all k ≥ 3; structure of counterexamples |
| [`41-tihany-conjecture`](41-tihany-conjecture) | Erdős–Lovász Tihany | odd-wheel and antihole splitting; (3,6) counterexamples with ω = 4 have ≥ 25 vertices |
| [`40-erdos-nesetril-delta4`](40-erdos-nesetril-delta4) | Erdős–Nešetřil, Δ = 4 | 20 colors under a four-cycle condition; HSY bound reduced to triangle-free 4-regular graphs |
| [`47-list-edge-coloring-kn`](47-list-edge-coloring-kn) | List edge-coloring of K_n | Alon–Tarsi criterion for K_n; K4 and K6 |
| [`45-kotzig-p1f-conjecture`](45-kotzig-p1f-conjecture) | Kotzig, perfect 1-factorizations | GK_{p+1} and GA_{2p} for all odd primes; certificates for K56 and K92 |
| [`48-gallai-path-decomposition`](48-gallai-path-decomposition) | Gallai, path decompositions | path number exactly 4 for unions of three edge-disjoint Hamilton cycles |
| [`33-woodall-conjecture`](33-woodall-conjecture) | Woodall, disjoint dijoins | the case τ = 2; source–sink reduction |
| [`39-inducibility-p4`](39-inducibility-p4) | Inducibility of P4 | I(P4) ≤ 0.2065637 at every order; I(P4) ≥ 6600/32767 |

The Lean proofs, generators and search programs were produced with AI coding agents operated by the author. No third-party Lean code was adapted.
