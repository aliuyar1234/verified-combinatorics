# Kotzig's Perfect 1-Factorization Conjecture

Lean 4 sources for Section 6 of [Eight Classical Graph Conjectures in Lean 4](../PAPER.pdf) ([source](../PAPER.tex)).

Status: checked by a local Lean build (Lean 4.34.0, standard library only, axioms limited to `propext`, `Classical.choice`, `Quot.sound`; no `sorry` or `native_decide`). Not submitted to Left to Solve and not independently reviewed.

## Results

- Both classical families GK_{p+1} and GA_{2p} for every odd prime p (`p1f_gk_prime`, `p1f_ga_prime`).
- Kernel certificates for the published P1Fs of K56 (Pike) and K92 (Maciosowski): `certificates/Cert56.lean`, `certificates/Cert92.lean`, via the verified checker `verifyP1F_sound`.
- K4, K6, K8 and K16, and the unit-multiplier restriction at the eight open orders ≤ 100 (`Cyclic.open_order_multiplier`).

**Open.** The orders 64, 66, 70, 76, 78, 88, 96, 100 and the full conjecture remain open.

## Check

```
cd lean
lake build
lake env lean Verify.lean
lake env leanchecker KotzigP1F.Solution
```

The two certificates are stand-alone files, checked from `lean/` after the library build:

```
lake env lean -j1 -DElab.async=false ../certificates/Cert56.lean
lake env lean -j1 -DElab.async=false ../certificates/Cert92.lean
```

The frozen statements are `lean/KotzigP1F/Defs.lean` and `lean/KotzigP1F/Targets.lean` (baseline commit `77b6367` of the original project repository). Search scripts and project notes are not mirrored here.
