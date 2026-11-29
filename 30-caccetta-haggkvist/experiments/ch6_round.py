"""Round a feasible host distribution and validate all its moments exactly."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np

from ch6_check import check

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable integer checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solution", type=Path)
    parser.add_argument("threshold", type=Fraction)
    parser.add_argument("output", type=Path)
    parser.add_argument("--scale", type=int, default=10**6)
    args = parser.parse_args()
    with np.load(args.solution) as data:
        weights = np.rint(data["x"] * args.scale).astype(int).tolist()
        hosts = data["hosts"].tolist()
    cert = dict(
        p=args.threshold.numerator,
        q=args.threshold.denominator,
        weights=[[h, w] for h, w in zip(hosts, weights, strict=True) if w],
    )
    check(cert)
    rows = ",\n".join("    " + json.dumps(row) for row in cert["weights"])
    args.output.write_text(
        f'{{\n  "p": {cert["p"]},\n  "q": {cert["q"]},\n  "weights": [\n{rows}\n  ]\n}}\n'
    )
