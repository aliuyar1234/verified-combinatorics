# Inducibility of the Four-Vertex Path

Lean 4 sources for Section 9 of [Eight Classical Graph Conjectures in Lean 4](../PAPER.pdf) ([source](../PAPER.tex)).

Status: checked by a local Lean build (Lean 4.34.0, standard library only, axioms limited to `propext`, `Classical.choice`, `Quot.sound`; no `sorry` or `native_decide`). Not submitted to Left to Solve and not independently reviewed.

## Results

- I(P4) ≤ 64551166987196613/312500000000000000 ≈ 0.2065637 at every finite order, from a kernel-checked seven-vertex flag certificate (`seven_host_upper`).
- Kielak's lower bound I(P4) ≥ 6600/32767 (`kielak_lower`, `beat_EvenZoharLinial2015`).
- Equivalence of the all-orders and asymptotic targets, and reusable flag-algebra machinery.

**Open.** The exact value of I(P4) remains open; the best known bounds are Kielak's and Lidický–Volec's.

## Check

`lean/InducibilityP4/SevenBookPSD03.lean` (2.6 MB) is omitted for size. Regenerate it first, from this folder; the script reproduces all `SevenBookPSD*.lean` modules byte for byte:

```
python3 generator/packed_identity_book.py
```

Then:

```
cd lean
lake build
lake env lean Verify.lean
lake env leanchecker InducibilityP4.Solution
```

The frozen statements are `lean/InducibilityP4/Defs.lean` and `lean/InducibilityP4/Targets.lean` (baseline commit `2c5b6ff` of the original project repository). Apart from the generator in `generator/`, search scripts and project notes are not mirrored here.
