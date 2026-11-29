"""Find a fresh exact sign tree for one of the published signed-pool designs."""

import argparse
import hashlib
import json
import sqlite3
from itertools import combinations, product
from pathlib import Path

import numpy as np

from round6_groups import pivot_minimizer, strict_cone
from round6_parallel import key_for
from round6_support import verify_claims, verify_tree


def bits(condition):
    return int.from_bytes(np.packbits(condition, bitorder="little").tobytes(), "little")


class SignedSearch:
    def __init__(self, design):
        self.goal = design["goal"]
        dimensions = design["sizes"]
        self.ranks = np.array([rank for length in dimensions for rank in range(1, length + 1)])
        positive_count = sum(dimensions[:2])
        self.balance = self.ranks.copy()
        self.balance[positive_count:] *= -1
        self.layers = []
        reduced = []
        for shape, charge in design["types"]:
            start = len(reduced)
            for box in product(*(combinations(range(m), k) for m, k in zip(dimensions, shape))):
                pos = [sum(x < i for x in selected) for selected, m in zip(box[:2], dimensions[:2])
                       for i in range(1, m + 1)]
                neg = [-sum(x >= m - i for x in selected) for selected, m in zip(box[2:], dimensions[2:])
                       for i in range(1, m + 1)]
                reduced.append(pos + neg)
            self.layers.append((charge, ((1 << (len(reduced) - start)) - 1) << start))
        self.reduced = np.array(reduced, dtype=np.int64)
        positive = self.reduced[:, :positive_count, None] * self.ranks[None, None, positive_count:]
        negative = self.reduced[:, None, positive_count:] * self.ranks[None, :positive_count, None]
        matrix = (positive + negative).reshape((len(reduced), -1))
        self.better = [bits(np.all(matrix >= row, axis=1)) for row in matrix]
        self.worse = [bits(np.all(matrix <= row, axis=1)) for row in matrix]
        self.promising = sorted(range(len(matrix)), key=lambda i: (self.better[i].bit_count(), i))
        self.universe = (1 << len(matrix)) - 1

    def weight(self, mask):
        return sum(charge * (mask & layer).bit_count() for charge, layer in self.layers)

    def branch(self, pos, neg, mask):
        known = self.weight(mask)
        scores = [known + self.weight(down & ~mask) for down in self.better]
        forced = [score >= self.goal for score in scores]
        # A strict negative row implies all smaller rows are also negative.
        included = 0
        border = []
        for i in self.promising:
            if forced[i] and not (included >> i) & 1:
                border.append(i)
                included |= self.worse[i]
        rows = sorted(set(border) | set(neg))
        matrix = np.vstack((self.reduced[rows], -self.reduced[list(pos)], self.balance, -self.balance))
        limits = np.r_[-np.ones(len(rows)), np.zeros(len(pos) + 2)]
        feasible, dual = strict_cone(matrix, limits, len(rows))
        if dual is not None:
            ns = [(i, m) for i, m in zip(rows, dual) if m]
            ps = [(i, m) for i, m in zip(pos, dual[len(rows):]) if m]
            # The two balance multipliers cancel after lifting to joint coordinates.
            # The independent replay checks every lifted coefficient before export.
            return ["leaf", ns, ps]
        sums = self.reduced @ feasible
        choices = [i for i, score in enumerate(scores) if known < score < self.goal and sums[i] >= -1e-7]
        if not choices:
            raise ArithmeticError("the remaining cone admits no advancing sign pivot")
        choices.sort(key=scores.__getitem__, reverse=True)
        chosen = choices[0]
        remaining = np.ones(len(choices), dtype=bool)
        candidates = np.asarray(choices)
        minimize = pivot_minimizer(matrix, True)
        for offset, i in enumerate(choices):
            if remaining[offset]:
                value, direction = minimize(self.reduced[i])
                if value >= -1e-8:
                    chosen = i
                    break
                remaining &= self.reduced[candidates] @ direction >= -1e-8
        if 25 * (scores[chosen] - known) < self.goal - known:
            excluded = mask | bits(forced)
            for i in neg:
                excluded |= self.worse[i]
            unknown = self.universe ^ excluded
            chosen = max(choices, key=lambda i: min(scores[i] - known, self.weight(self.worse[i] & unknown)))
        return ["split", chosen]

    def tree(self, database, design_id, pos=(), neg=(), mask=0):
        key = key_for(pos, neg)
        found = database.execute("SELECT result FROM nodes WHERE design=? AND path=?", (design_id, key)).fetchone()
        if found is None:
            node = self.branch(pos, neg, mask)
            database.execute("INSERT OR IGNORE INTO nodes VALUES (?, ?, ?)", (design_id, key, json.dumps(node)))
            found = database.execute("SELECT result FROM nodes WHERE design=? AND path=?", (design_id, key)).fetchone()
        node = json.loads(found[0])
        if node[0] == "leaf":
            return node
        _, i = node
        positive = self.tree(database, design_id, pos + (i,), neg, mask | self.better[i])
        negative = self.tree(database, design_id, pos, neg + (i,), mask)
        return ["split", i, positive, negative]


def run(certificate, cache):
    design = certificate["design"]
    verify_claims(design)
    if design["goal"] == 0:
        tree = None
    else:
        design_id = hashlib.sha256(json.dumps(design, sort_keys=True).encode()).digest()
        with sqlite3.connect(cache, isolation_level=None, timeout=120) as database:
            database.execute("PRAGMA journal_mode=WAL")
            database.execute("CREATE TABLE IF NOT EXISTS nodes "
                             "(design BLOB, path BLOB, result TEXT NOT NULL, PRIMARY KEY(design, path))")
            tree = SignedSearch(design).tree(database, design_id)
    result = dict(certificate, tree=tree, stats=verify_tree(design, tree))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate_file", type=Path)
    parser.add_argument("--positive", required=True, type=int)
    parser.add_argument("--cache", type=Path, help="Optional SQLite file for resuming the same design")
    parser.add_argument("--output", type=Path, help="Optional JSON file for the newly checked sign tree")
    args = parser.parse_args()
    documents = json.loads(args.certificate_file.read_text())
    selected = next((c for c in documents if c["design"]["p"] == args.positive), None)
    if selected is None:
        parser.error("no certificate for that positive-entry count")
    result = run(selected, str(args.cache) if args.cache else ":memory:")
    n = result["design"]["n"]
    nodes, leaves, rows = result["stats"]
    print(f"Replayed the exact size-{n} support proof with {nodes} nodes, {leaves} leaves and {rows} rows.")
    if args.output:
        from round6_regions import replace_text
        replace_text(args.output, json.dumps(result, separators=(",", ":")) + "\n")
