"""Emit the small graph-specific data used by the RoundTwo Lean proofs."""

import argparse
from pathlib import Path

from apex_paths import find
from fiber import orbits


def generate(order, sep):
    vs, *_ = orbits(order, sep, audit=True, details=True)
    shift, _, (tri, paths) = find(order, sep)
    assert shift == 0
    top = order - 1
    rank = {v: i for i, v in enumerate(sorted(vs))}
    inv = sum(i << (10 * v) for v, i in rank.items())

    def path(rows):
        return (
            "["
            + ", ".join(f"({rank[v]}, {str(bool(b)).lower()})" for v, b in rows)
            + "]"
        )

    cells = ",\n  ".join(
        f"⟨{m}, {rank[a]}, {path(from_false)}, {path(from_true)}⟩"
        for m, a, from_false, from_true in paths
    )
    triangles = ", ".join(str(tuple(rank[a] for a in t)) for t in tri)
    return f"""import Folkman.Punctured

namespace Folkman.Solution.RoundTwo

abbrev order := {order}
abbrev top := {top}
abbrev Vertex := Fin order
def coordinates : Array Nat := #{sorted(vs)}

def label (v : Vertex) := if v.val = top then 786 else coordinates[v.val]!
def candidate := Punctured.labeledGraph label

theorem candidate_k4Free : K4Free candidate := Punctured.labeledGraph_k4Free label

def keepBits : Nat := {sum(1 << v for v in vs)}

def vertexFor (residue : Fin 785) : Vertex :=
  ⟨(({inv} >>> (10*residue.val)) % 1024) % order,Nat.mod_lt _ (by decide)⟩

abbrev State := Vertex × Bool
structure Witness where
  mask : Fin 1024
  pivot : Vertex
  fromFalse : List State
  fromTrue : List State

def witnesses : List Witness := [
  {cells}]

def coreTriangles : List (Vertex × Vertex × Vertex) := [
  {triangles}]

end Folkman.Solution.RoundTwo
"""


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("order", type=int)
    p.add_argument("separation", type=int)
    args = p.parse_args()
    root = Path(__file__).resolve().parents[1]
    (root / "lean/Folkman/RoundTwoData.lean").write_text(
        generate(args.order, args.separation)
    )
