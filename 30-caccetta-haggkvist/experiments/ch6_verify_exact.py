"""Check integer square factors and signed degree multipliers on all six-host tables."""

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from ch_check import flag

TABLES = Path(__file__).resolve().parents[1] / "lean/.lake/ch6/tables"
TABLE_HASH = "2d47d85293b82dc1d21b14bf8cae43201b34085dbdead31a6402e01f3fd6460a"


def integer(value):
    if type(value) is not int:
        raise ValueError("expected an integer")
    return value


def host_scores(cert, path=None):
    p, q = map(integer, (cert["p"], cert["q"]))
    if not 0 < p < q:
        raise ValueError("invalid threshold")
    multipliers = {}
    for kind, typ, mask, weight in cert["linear"]:
        key = (integer(kind), integer(typ), integer(mask))
        if key in multipliers or kind not in (0, 1) or (kind and weight < 0):
            raise ValueError("invalid linear row")
        multipliers[key] = integer(weight)
    gram = {}
    for block in cert["squares"]:
        r, t = integer(block["roots"]), integer(block["type"])
        if (
            r not in (0, 2, 4)
            or not 0 <= t < 3 ** (r * (r - 1) // 2)
            or flag(t, r, 0) != t
        ):
            raise ValueError("invalid canonical root type")
        for d, row in block["factors"]:
            entries = [(integer(a), integer(v)) for a, v in row]
            if integer(d) <= 0 or len({a for a, _ in entries}) != len(entries):
                raise ValueError("invalid square factor")
            for a, x in entries:
                for b, y in entries:
                    if a <= b:
                        key = (r, t, a, b)
                        gram[key] = gram.get(key, 0) + d * x * y
    if path is None:
        from ch6_hosts import independent_scores

        return independent_scores(p, q, multipliers, gram)
    scores = {}
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            tag, *fields = line.split()
            if tag == b"H":
                host = int(fields[0])
                scores[host] = 0
            elif tag == b"G":
                r, t, a, b, count = map(int, fields)
                scores[host] += q * count * gram.get((r, t, a, b), 0)
            elif tag == b"L":
                k, t, m, a, b = map(int, fields)
                scores[host] += multipliers.get((k, t, m), 0) * (q * a - p * b)
            else:
                raise ValueError("unknown table record")
    if digest.hexdigest() != TABLE_HASH or len(scores) != 6583:
        raise ValueError("expected the complete six-host table")
    return scores


def maximum(cert, path=None):
    return max((v, h) for h, v in host_scores(cert, path).items())


def strict_interval(cert, scores, path=None):
    """Find c in (0, 1) where these fixed integer multipliers make every score negative."""
    p, q = cert["p"], cert["q"]
    shifted = host_scores(dict(cert, p=2 * p + 1, q=2 * q), path)
    low, high = (Fraction(0), None), (Fraction(1), None)
    for host, score in scores.items():
        # At p/q the integer score is q*A - p*B. The shift recovers B exactly.
        slope = 2 * score - shifted[host]
        if slope:
            boundary = Fraction(score + p * slope, q * slope)
            if slope > 0 and boundary > low[0]:
                low = boundary, host
            if slope < 0 and boundary < high[0]:
                high = boundary, host
        elif score >= 0:
            raise ValueError(f"host {host} has a constant nonnegative score")
    return low, high


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument(
        "--tables",
        type=Path,
        help="use the hash-checked search tables instead of rebuilding all counts",
    )
    parser.add_argument(
        "--interval",
        action="store_true",
        help="also compute the exact open threshold interval for these factors",
    )
    args = parser.parse_args()
    cert = json.loads(args.certificate.read_text())
    scores = host_scores(cert, args.tables)
    score, host = max((v, h) for h, v in scores.items())
    print(f"Maximum integer score on 6583 hosts: {score} (host {host})")
    if score >= 0:
        raise SystemExit("strict negativity failed")
    if args.interval:
        low, high = strict_interval(cert, scores, args.tables)
        print(
            f"Strict interval: ({low[0]}, {high[0]}); endpoint hosts: {low[1]}, {high[1]}"
        )
