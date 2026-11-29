"""Clear the ten denominators of the class-sum change of coordinates."""

from fractions import Fraction
from itertools import permutations, combinations
from math import lcm
from pathlib import Path
from fiber import orbits
import argparse


def tables(order, separation):
    es, *_ = orbits(order, separation)
    pairs = sorted(combinations(range(5), 2), key=lambda p: (p[1], p[0]))
    count = [13 * sum(tuple(sorted((a % 5, b % 5))) == p for a, b in es) for p in pairs]
    templates = []
    for tail in permutations(range(1, 5)):
        if tail[0] > tail[-1]:
            continue
        path = (0,) + tail
        red = {frozenset(e) for e in zip(path, path[1:] + path[:1])}
        templates.append([1 if frozenset(pair) in red else -1 for pair in pairs])
    g = [[sum(t[i] * t[j] for t in templates) for j in range(10)] for i in range(10)]
    a = [
        [Fraction(13 * (i == j) + g[i][j] * count[j]) for j in range(10)]
        + list(map(Fraction, g[i]))
        for i in range(10)
    ]
    for i in range(10):
        pivot = a[i][i]
        a[i] = [v / pivot for v in a[i]]
        for k in range(10):
            if k != i:
                q = a[k][i]
                a[k] = [v - q * u for v, u in zip(a[k], a[i])]
    inv = [v for row in a for v in row[10:]]
    z = lcm(*(f.denominator for f in inv))

    def array(xs):
        return "#[" + ", ".join(map(str, xs)) + "]"

    return f"""namespace Folkman.Solution.RoundTwo.Basis

def counts (i : Fin 10) : Nat := ({array(count)} : Array Nat)[i.val]!
def kernel (i j : Fin 10) : Int :=
  ({array(v for row in g for v in row)} : Array Int)[10*i.val+j.val]!

def denominator : Int := {z}
def inverseTerm (i j : Fin 10) : Int :=
  ({array(int(f * z) for f in inv)} : Array Int)[10*i.val+j.val]!

end Folkman.Solution.RoundTwo.Basis
"""


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("order", type=int)
    p.add_argument("separation", type=int)
    args = p.parse_args()
    (Path(__file__).resolve().parents[1] / "lean/Folkman/BasisData.lean").write_text(
        tables(args.order, args.separation)
    )
