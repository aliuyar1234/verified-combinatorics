"""Recompute the root bounds, symmetries, and claimed certificate coverage."""

import csv
import gzip
import itertools
import json
from pathlib import Path

from check_boxes import check as check_box
from check_cover import check_data
from fiber_check import Geometry, check as check_fiber
from hunt_graphs import EDGES


def orbit_maps():
    out = []
    for edges in EDGES:
        e = {frozenset((i - 1, j - 1)) for i, j in edges}
        group = [
            p
            for p in itertools.permutations(range(8))
            if all(frozenset((p[i], p[j])) in e for i, j in e)
        ]
        out.append([min(p[i] for p in group) for i in range(8)])
    return out


def check_bottleneck(data):
    root = data["root_zero_based"]
    source = data["donor_zero_based"]
    stock = data["placement_row_major"]
    quota = data["row_quota"]
    geometry = Geometry(root)
    assert sum(stock) == 85 and stock[source] == 41
    assert geometry.reachable(tuple(quota), root // 8)
    reserved = stock.copy()
    reserved[source] = 0
    cost = sum(
        (1 << geometry.d[source // 8][i])
        * max(0, 8 * b - sum(reserved[8 * i : 8 * i + 8]))
        for i, b in enumerate(quota)
    )
    assert cost == data["donor_cost"] <= stock[source]

    def replay(placement, moves):
        played = placement.copy()
        for u, v, k in moves:
            assert k > 0 and played[u] >= 2 * k and v in geometry.product[u]
            played[u] -= 2 * k
            played[v] += k
        assert played[root] >= 1

    replay(stock, data["legal_moves_zero_based"])
    trial = data["size64_trial"]
    stock64 = trial["placement_row_major"]
    assert len(stock64) == 64 and all(type(v) is int and v >= 0 for v in stock64)
    assert sum(stock64) == 64 and stock64[source] == 29
    replay(stock64, trial["legal_moves_zero_based"])


def verified_table(directory):
    maps = orbit_maps()
    records = {}
    with gzip.open(directory / "covers.json.gz", "rt") as f:
        for data in json.load(f):
            r, k, *_ = check_data(data)
            a, b = data["factors"]
            assert (a, b, r) not in records
            records[a, b, r] = [k, "cover"]
    for file in sorted(directory.glob("*.json")):
        data = json.loads(file.read_text())
        if file.name.startswith("cover"):
            r, k, *_ = check_data(data)
        elif file.name.startswith("fiber"):
            r, k, _ = check_fiber(data)
        else:
            r, k, _ = check_box(data)
        if k <= records[1, 1, r][0]:
            records[1, 1, r] = [k, file.stem]
    table = []
    for a, b in itertools.combinations_with_replacement(range(1, 4), 2):
        counts = {}
        for u, v in itertools.product(range(8), repeat=2):
            i, j = maps[a - 1][u], maps[b - 1][v]
            if a == b and i > j:
                i, j = j, i
            r = 8 * i + j
            counts[r] = counts.get(r, 0) + 1
        for r, count in sorted(counts.items()):
            bound, cert = records[a, b, r]
            table.append((a, b, r // 8 + 1, r % 8 + 1, count, bound, cert))
    assert len(records) == len(table) == 153
    return table


def verify_lean_sources(directory, table):
    reps = {8 * (i - 1) + j - 1 for a, b, i, j, _, _, _ in table if (a, b) == (1, 1)}
    verified = {}

    def include(record):
        root, bound, _ = record
        assert root in reps and root not in verified
        verified[root] = bound

    with gzip.open(directory / "lean_orbits.json.gz", "rt") as f:
        for data in json.load(f):
            include(check_box(data))
    for root in (22, 54):
        include(check_box(json.loads((directory / f"lean{root}.json").read_text())))
    for source in sorted((directory / "lean_fibers").glob("*.json.gz")):
        with gzip.open(source, "rt") as f:
            include(check_fiber(json.load(f)))
    assert set(verified) == reps
    return max(verified.values())


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    a = p.parse_args()
    if not __debug__:
        raise RuntimeError("Run the verifiers with Python assertions enabled.")
    here = Path(__file__).parent
    check_bottleneck(json.loads((here / "bottleneck.json").read_text()))
    table = verified_table(here / "certificates")
    print(
        "Lean certificate inputs: all 21 orbit representatives, upper",
        verify_lean_sources(here / "certificates", table),
        flush=True,
    )
    path = here / "root_bounds.tsv"
    header = (
        "factor_A",
        "factor_B",
        "root_row",
        "root_col",
        "labelled_roots",
        "upper_bound",
        "certificate",
    )
    if a.write:
        with path.open("w") as out:
            w = csv.writer(out, delimiter="\t", lineterminator="\n")
            w.writerow(header)
            w.writerows(table)
    else:
        with path.open() as inp:
            w = csv.reader(inp, delimiter="\t")
            assert tuple(next(w)) == header
            assert list(w) == [list(map(str, row)) for row in table]
    for key, grp in itertools.groupby(table, key=lambda row: row[:2]):
        rows = list(grp)
        print(
            *key,
            "upper",
            max(x[5] for x in rows),
            "exact roots",
            sum(x[4] for x in rows if x[5] == 64),
        )
