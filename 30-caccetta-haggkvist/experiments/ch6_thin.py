"""Lower a feasible regular six-host threshold by independently retaining arcs."""

import argparse
import json
from array import array
from fractions import Fraction
from math import gcd
from pathlib import Path

from ch6_hosts import hosts, orbit


def thin(cert, threshold):
    if cert.get("regular") is not True:
        raise ValueError("expected a regular host distribution")
    rate = threshold / Fraction(cert["p"], cert["q"])
    if not 0 < rate <= 1:
        raise ValueError("threshold must be positive and at most the initial threshold")
    representatives = sorted(hosts(6))
    canonical = array("i", [-1]) * 3**15
    for i, h in enumerate(representatives):
        for label in orbit(6, h):
            canonical[label] = i
    a, b = rate.as_integer_ratio()
    factors = [
        [a**k * (b - a) ** (m - k) * b ** (15 - m) for k in range(m + 1)]
        for m in range(16)
    ]
    out = [0] * len(representatives)
    for h, weight in cert["weights"]:
        subsets = [(0, 0)]
        edges = 0
        for j in range(15):
            place = 3**j
            value = (h // place % 3) * place
            if value:
                subsets += [(k + value, n + 1) for k, n in subsets]
                edges += 1
        for sub, size in subsets:
            i = canonical[sub]
            if i < 0:
                raise ValueError("unrecognized subgraph")
            out[i] += weight * factors[edges][size]
    total = sum(w for _, w in cert["weights"])
    if sum(out) != total * b**15:
        raise ValueError("failed to preserve total probability")
    divisor = gcd(*out)
    return dict(
        p=threshold.numerator,
        q=threshold.denominator,
        regular=True,
        weights=[
            [h, w // divisor] for h, w in zip(representatives, out, strict=True) if w
        ],
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("threshold", type=Fraction)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = thin(json.loads(args.certificate.read_text()), args.threshold)
    args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
