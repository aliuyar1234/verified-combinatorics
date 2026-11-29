# Edge Folkman Number $F_e(3, 3; 4)$ (Erdős–Hajnal 1967)

## Statement
Determine or improve the bounds on the **"most wanted Folkman number"** $F_e(3, 3; 4)$: the smallest number of vertices $n$ of a $K_4$-free simple graph $G$ such that every 2-edge-coloring of $G$ contains a monochromatic triangle ($G \to (3, 3)^e$).

## Current World Records (as of November 2026)
- **Lower bound:** $F_e(3, 3; 4) \ge 21$ (Bikov & Nenov, 2020).
- **Published upper bound:** $F_e(3, 3; 4) \le 786$ (Lange, Radziszowski, & Xu, 2012/2014, via MAX-CUT SDP relaxation on a vertex-deleted residue graph; `785` mentioned in follow-up notes).
- **Famous candidate:** Exoo's cubic-residue graph $G_{127}$ on $\mathbb{Z}_{127}$ (`n = 127`); Ron Graham offered $100 for $F_e(3, 3; 4) < 100$.

## Frozen Targets (`lean/Folkman/Targets.lean`)
- Calibrations: `Target_Fe334_941`, `Target_Fe334_786`
- **Upper-bound world records:** `Target_Fe334_Beat786`, `Target_Fe334_Beat785`, `Target_Fe334_Le700`, `Target_Fe334_Le500`, `Target_Fe334_Le300`, `Target_Fe334_Le127`, `Target_Fe334_Lt100`
- **Lower-bound world records:** `Target_Fe334_Lower21` ($\ge 22$), `Target_Fe334_Lower22` ($\ge 23$)

## Verification Protocol
- Pure Lean 4.34.0 stdlib only (no Mathlib), strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`, `csimp`.
- `Defs.lean` and `Targets.lean` are frozen at the baseline commit.
- Verified with `lake build`, `lake env lean Verify.lean`, and `lake env leanchecker Folkman.Solution`.
