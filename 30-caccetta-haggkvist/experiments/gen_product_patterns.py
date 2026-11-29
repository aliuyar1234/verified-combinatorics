"""Generate the four root-pattern projections and prove which arcs each score uses."""

from itertools import combinations
from pathlib import Path

root = Path(__file__).resolve().parents[1] / "lean/CaccettaHaggkvist"
pairs = list(combinations(range(6), 2))
five = [e for e in pairs if e[1] < 5]


def literal(xs):
    return "[" + ",".join(xs) + "]"


arg = [f"x{i}" for i in range(15)]


def mkgraph(x):
    return "productGraph " + " ".join(x)


out = (
    """import CaccettaHaggkvist.ProductScore6
import CaccettaHaggkvist.PackedGram6
namespace CaccettaHaggkvist.Canon6
open Density FlagCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
def productGraph ("""
    + " ".join(arg)
    + """ : E) : Matrix := """
    + literal(
        [
            literal(
                [
                    ".z"
                    if i == j
                    else arg[pairs.index((i, j))]
                    if i < j
                    else arg[pairs.index((j, i))] + ".rev"
                    for j in range(6)
                ]
            )
            for i in range(6)
        ]
    )
    + """
def prodEdge (xs : List E) (i : Nat) := xs[i]?.getD .z
"""
)
for r in range(1, 5):
    typ = list(combinations(range(r), 2))
    pref = [(i, j) for j in range(r, 5) for i in range(r)] + (
        [(1, 2), (3, 4)] if r == 1 else []
    )
    end = [(i, 5) for i in range(r)]

    def actual(edges):
        return literal([arg[pairs.index(e)] for e in edges])

    def get(edges):
        return literal([f"prodEdge u {five.index(e)}" for e in edges])

    out += f"def productType{r} (u : List E) := pack {get(typ)}\n"
    out += f"def productPrefix{r} (u : List E) := pack {get(pref)}\n"
    slots = {
        e: f"(prodEdge (unpack {len(edges)} {part}) {i})"
        for edges, part in [(typ, "t"), (pref, "h"), (end, "v")]
        for i, e in enumerate(edges)
    }
    out += f"def pattern{r} (t h v : Nat) := {mkgraph([slots.get(e, '.z') for e in pairs])}\n"
    out += f"theorem pattern{r}_eq (blocks : Matrix → List (ProductBlock {r})) (p q) ({' '.join(arg)} : E) :\n"
    out += f" groupScore blocks p q (pattern{r} (pack {actual(typ)}) (pack {actual(pref)}) (pack {actual(end)})) = groupScore blocks p q ({mkgraph(arg)}) := by\n"
    out += f"  unfold pattern{r}\n"
    for edges in (typ, pref, end):
        if edges:
            out += f"  rw [show unpack {len(edges)} (pack {actual(edges)}) = {actual(edges)} from unpack_pack {actual(edges)}]\n"
    out += "  unfold groupScore groupEval\n  congr 1\n  funext b\n"
    out += "  rcases b with ⟨sz,ps,en,ind,gram,wt⟩\n"
    out += f"  by_cases ok : {r}+(sz+(sz+ps.length))=6 ∧ ps ≠ []\n  · simp only [ok, ↓reduceIte]\n"
    out += "    have hp : 0 < ps.length := List.length_pos_iff.mpr ok.2\n"
    bound = (5 - r) // 2
    out += (
        "    have hs : "
        + " ∨ ".join(f"sz={i}" for i in range(bound + 1))
        + " := by omega\n"
    )
    out += "    rcases hs with " + " | ".join("rfl" for _ in range(bound + 1)) + "\n"
    for size in range(bound + 1):
        k = 6 - r - 2 * size
        out += "    · " + (
            "cases ps with | nil => simp at ok | cons z0 ps =>\n" if k else ""
        )
        for j in range(1, k):
            out += (
                " " * (8 + 2 * j)
                + f"cases ps with | nil => simp at ok | cons z{j} ps =>\n"
            )
        out += (
            " " * (8 + 2 * k)
            + "cases ps with\n"
            + " " * (8 + 2 * k)
            + "| nil => rfl\n"
            + " " * (8 + 2 * k)
            + "| cons z ps => simp at ok <;> omega\n"
        )
    out += "  · simp [ok]\n\n"
out += "end CaccettaHaggkvist.Canon6\n"
(root / "ProductPattern6.lean").write_text(out)
