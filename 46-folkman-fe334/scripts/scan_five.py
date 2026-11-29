"""Scout every symmetric unit-subgroup connection set at orders 5m < 785."""

from collections import Counter
from math import gcd
from pathlib import Path
import subprocess
import tempfile


def subgroups(n):
    """Enumerate by adjoining one unit to every K4-free subgroup containing -1."""
    initial = frozenset((1, n - 1))
    todo, seen = [initial], {initial}
    units = {i for i in range(1, n) if gcd(n, i) == 1}
    while todo:
        h = todo.pop()
        common = {z for z in h if (z - 1) % n in h}
        if any((z - y) % n in h for z in common for y in common):
            continue  # all overgroups contain this same K4
        yield h, common
        remaining = units - h
        while remaining:
            s = min(remaining)
            generator = s
            coset = {s * d % n for d in h}
            remaining -= coset
            closure = set(h)
            while s not in closure:
                closure.update(coset)
                s = s * generator % n
                coset = {s * d % n for d in h}
            group = frozenset(closure)
            if group not in seen:
                seen.add(group)
                todo.append(group)


def alternative(n, h, common, solver):
    # Give each edge a variable modulo translations by five.
    reps = [(a, d) for a in range(5) for d in sorted(h) if 2 * d < n]
    ids = {e: i for i, e in enumerate(reps, 1)}

    def var(a, b):
        d = (b - a) % n
        return ids[(a % 5, d)] if 2 * d < n else ids[(b % 5, n - d)]

    clauses = set()
    for a, d in reps:
        for z in common:
            tri = tuple(
                sorted([var(a, a + d), var(a, a + d * z), var(a + d, a + d * z)])
            )
            clauses.add(tri)
            clauses.add(tuple(-j for j in tri))
    first = var(0, 1)
    clauses.add((first,))
    clauses.add(tuple(-v for (a, d), v in ids.items() if {a, (a + d) % 5} == {0, 1}))
    with tempfile.TemporaryDirectory(
        dir=Path(__file__).resolve().parents[1] / "tmp"
    ) as work:
        cnf = Path(work) / "scan.cnf"
        cnf.write_text(
            f"p cnf {len(ids)} {len(clauses)}\n"
            + "".join(" ".join(map(str, c)) + " 0\n" for c in sorted(clauses))
        )
        res = subprocess.run(
            [solver, "-q", "-t", "2", cnf], capture_output=True, text=True
        )
    if res.returncode == 10:
        model = {
            int(v)
            for line in res.stdout.splitlines()
            if line.startswith("v ")
            for v in line.split()[1:]
            if int(v)
        }
        assert all(any(v in model for v in c) for c in clauses)
        assert all(i in model or -i in model for i in ids.values())
        assert not any(-i in model for i in model)
        return "alternative coloring"
    if res.returncode not in (0, 20):
        raise RuntimeError(res.stderr)
    return "unresolved"


def quotient_witness(n, group):
    # SAT found this coloring on the 73-vertex projection of the order-365 base.
    if n != 365 or len(group) != 72:
        return False
    mask = 0x1BB77A96E95B7E9AF5164EADF266CE9737A77AB57B6DEA7AFD4AEC8CCABEB3694D2A26548F9A46DE6D49C99535B3562E9D4C5D39D2A29F10CBA9BD4D96A34DEA8A684CD329A7734D28EAA69A98E6834A9644B
    edges = sorted({tuple(sorted((a, (a + d) % 73))) for a in range(73) for d in group})
    colors = {e: (mask >> i) & 1 for i, e in enumerate(edges)}

    def color(a, b):
        return colors[tuple(sorted((a % 73, b % 73)))]

    for a, b in edges:
        for c in range(b + 1, 73):
            if (
                (a, c) in colors
                and (b, c) in colors
                and color(a, b) == color(b, c) == color(a, c)
            ):
                return False
    return (
        len(
            {color(a, (a + d) % n) for a in range(0, n, 5) for d in group if d % 5 == 1}
        )
        == 2
    )


def main(solver):
    (Path(__file__).resolve().parents[1] / "tmp").mkdir(exist_ok=True)
    counts = Counter()
    for n in range(5, 785, 5):
        if n % 2 == 0 or n % 3 == 0:
            # A proper vertex coloring by parity or modulo 3 extends to a
            # proper 4-coloring after adding any single apex.
            counts["orders with 2 or 3 coloring"] += 1
            continue
        for h, common in subgroups(n):
            if len({z % 5 for z in common}) < 3:
                # An edge of difference 1 can be flipped in a suitable pentagon
                # coloring when one third class is missing. For n=5 the same
                # argument need not establish a disagreement within a class.
                counts["missing third class"] += 1
            else:
                result = alternative(n, h, common, solver)
                if result == "unresolved" and quotient_witness(n, h):
                    result = "alternative quotient coloring"
                counts[result] += 1
                if result == "unresolved":
                    print(n, len(h), sorted(h), flush=True)
    print(dict(counts))


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--solver", default="cadical")
    main(parser.parse_args().solver)
