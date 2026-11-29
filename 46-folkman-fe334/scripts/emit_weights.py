"""Convert the audited Python orbit weights to the canonical Lean indexing."""

import argparse
from pathlib import Path

from candidates import connection
from fiber import SCALE, orbits


def encode(order, separation, weights):
    vertices, reps, _, _ = orbits(order, separation, audit=True, details=True)
    steps = connection(785, 53)
    powers = [pow(53, 12 * i, 785) for i in range(13)]
    phase = {}
    for d in sorted(steps):
        if d not in phase:
            phase.update({a * d % 785: r for r, a in enumerate(powers)})
    lookup = {}
    for tri, weight in zip(reps, weights, strict=True):
        a, b, c = sorted(tri, key=lambda v: v % 5)
        rotate = powers[-phase[(b - a) % 785]]
        key = tuple(v * rotate % 785 for v in (a, b - a, c - a))
        assert key not in lookup
        lookup[key] = weight
    keys = [
        (a, d, q)
        for a in sorted(vertices)
        for d in sorted(steps)
        if phase[d] == 0
        for q in sorted(steps)
        if (q - d) % 785 in steps
        if (a + d) % 785 in vertices
        and (a + q) % 785 in vertices
        and a % 5 < (a + d) % 5 < (a + q) % 5
    ]
    assert set(keys) == lookup.keys() and len(keys) == len(lookup)
    packed = []
    for start in range(0, len(keys), 32):
        values = [lookup[key] + 4 * SCALE for key in keys[start : start + 32]]
        assert all(0 <= v < 2**37 for v in values)
        packed.append(sum(v << (37 * i) for i, v in enumerate(values)))
    data = ",\n  ".join(hex(x) for x in packed)
    return f"""namespace Folkman.Solution.RoundTwo

-- Each limb stores 32 signed weights in base 2^37 after adding 40000000000.
private def packedWeights : Array Nat := #[
  {data}]

def weightCount : Nat := {len(keys)}
def weightAt (i : Nat) : Int :=
  Int.ofNat (((packedWeights[i/32]! >>> (37*(i%32))) % 2^37)) - 40000000000

end Folkman.Solution.RoundTwo
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("order", type=int)
    parser.add_argument("separation", type=int)
    parser.add_argument("weights", type=Path)
    args = parser.parse_args()
    weights = [int(v) for v in args.weights.read_text().split()]
    root = Path(__file__).resolve().parents[1]
    (root / "lean/Folkman/RoundTwoWeights.lean").write_text(
        encode(args.order, args.separation, weights)
    )
