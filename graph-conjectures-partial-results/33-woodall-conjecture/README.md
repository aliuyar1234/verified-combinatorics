# Woodall's Conjecture on Disjoint Dijoins

Lean 4 sources for Section 8 of [Eight Classical Graph Conjectures in Lean 4](../PAPER.pdf) ([source](../PAPER.tex)).

Status: checked by a local Lean build (Lean 4.34.0, standard library only, axioms limited to `propext`, `Classical.choice`, `Quot.sound`; no `sorry` or `native_decide`). Not submitted to Left to Solve and not independently reviewed.

## Results

- The case τ = 2 (`woodall_two`).
- Equivalence of the multigraph and simple-digraph forms, and a source–sink reduction for every k and r (`sourceSink_reduction`).
- Contraction lemmas, three dijoins from a deletable dijoin, and a conditional flow step at τ ≥ 13 (hypotheses for Seymour's 6-flow theorem and a branching step are explicit, not axioms).

**Open.** Woodall's conjecture remains open for every τ ≥ 3.

## Check

```
cd lean
lake build
lake env lean WoodallConjecture/Verify.lean
lake env leanchecker WoodallConjecture.Solution
```

The frozen statements are `lean/WoodallConjecture/Defs.lean` and `lean/WoodallConjecture/Targets.lean` (baseline commit `d42c5b8` of the original project repository). Search scripts and project notes are not mirrored here.
