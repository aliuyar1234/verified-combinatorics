"""Generate the finite incidence-map certificates checked by Lean's kernel."""
from itertools import permutations
from pathlib import Path

from sat_kernel import patterns

BASE = Path(__file__).resolve().parents[1] / "lean" / "AharoniBerger"
TERMINALS = [
    [11,13,14,15,15], [7,9,10,12,15,15], [7,9,9,14,14,15],
    [3,5,9,9,14,14,14], [7,7,9,9,10,12,14], [7,9,11,13,14,14],
    [7,9,10,13,14,15], [3,9,13,14,14,15], [3,11,13,13,14,14],
    [9,14,15,15,15],
]


def pack(digits, base):
    return sum(x * base**i for i, x in enumerate(digits))


def image(source, target):
    # Each vertex must be sent to one vertex containing all its incident
    # colors. Once assigned, these particular colors are used at that vertex.
    order = sorted(range(len(source)), key=lambda i: -source[i].bit_count())
    mapping = [0] * len(source)

    def visit(depth, available):
        if depth == len(order):
            return True
        i = order[depth]
        mask = source[i]
        if not mask:
            return visit(depth + 1, available)
        for j, remaining in enumerate(available):
            if mask & remaining == mask:
                nxt = available.copy()
                nxt[j] ^= mask
                mapping[i] = j
                if visit(depth + 1, nxt):
                    return True
        return False

    return mapping if visit(0, target) else None


def certificate(s, x, z):
    if x == z or s[x] & 3 != 3 or s[z] & 5 != 5:
        return 0
    rows = list(s)
    rows[x] ^= 2
    rows[z] ^= 5
    for p0 in permutations(range(3)):
        p = p0 + (3,)
        masks = [sum(1 << p[i] for i in range(4) if v >> i & 1) for v in rows]
        for k, t in enumerate(TERMINALS):
            lab = image(masks, t)
            if lab is not None:
                return k + 16 * (pack(p, 4) + 256 * pack(lab, 8))
    raise ValueError((s, x, z))


def literal(items):
    return str(list(items)).replace(" ", "")


def main():
    ss = list(patterns(4, 5))
    # Each shard certifies its own witnesses. Separate declarations avoid
    # rechecking an entire list through one long reduction.
    groups = [[] for _ in range(6)]
    for i, s in enumerate(ss):
        vals = [certificate(s,x,z) for x in range(len(s)) for z in range(len(s))]
        groups[i // 8].append(f"""theorem padCase{i} : HasMaps {literal(s)} :=
  of_checked {literal(s)} {literal(vals)} (by decide)""")
    for g, body in enumerate(groups):
        path = BASE / f"FivePadCases{g}.lean"
        path.write_text("import AharoniBerger.FivePadKernel\n\nnamespace AharoniBerger.FiveObstBoards\n\n"
                        +"\n\n".join(body)+"\n\nend AharoniBerger.FiveObstBoards\n")
    imports = "".join(f"import AharoniBerger.FivePadCases{g}\n" for g in range(len(groups)))
    boards = "[\n  " + ",\n  ".join(literal(s) for s in ss) + "]"
    branches = "|".join(["e"] * len(ss))
    proofs = "\n".join(f"  · exact padCase{i}" for i in range(len(ss)))
    (BASE / "FivePadCheck.lean").write_text(imports + f"""
namespace AharoniBerger.FiveObstBoards

private def catalogue : List (List Nat) := {boards}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem catalogue_exact : padShapes = catalogue := by decide

/-- Every padded board and every legal pair of auxiliary vertices has a
row-preserving vertex map to a checked terminal board. -/
theorem pad_maps (s : List Nat) (h : s ∈ padShapes) : HasMaps s := by
  rw [catalogue_exact] at h
  simp only [catalogue,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with {branches} <;> subst s
{proofs}

end AharoniBerger.FiveObstBoards
""")


if __name__ == "__main__":
    main()
