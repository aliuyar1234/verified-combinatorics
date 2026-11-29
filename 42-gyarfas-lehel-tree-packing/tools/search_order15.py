"""Parallel witness discovery for the two largest odd trees at order fifteen."""

import ctypes
import itertools
import random
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from tree_catalogue import canon, edges, graph, half

ROOT = Path(__file__).resolve().parents[1]


def prior_hosts(k=11):
    source = (ROOT / f"lean/TreePacking/Certificates/Host{k}.lean").read_text()
    hosts = []
    for width, bits, support in re.findall(r"⟨(\d+),(\d+),(\d+)⟩", source):
        width, bits = int(width), int(bits)
        hosts.append(
            (
                graph(
                    width,
                    [
                        (a, b)
                        for a, b in itertools.combinations(range(width), 2)
                        if bits >> (16 * a + b) & 1
                    ],
                ),
                int(support),
            )
        )
    return hosts


def near_half(match):
    original = set(edges(half(13)))
    bank = {}
    for rem in sorted(original):
        for add in itertools.combinations(range(15), 2):
            if add in original:
                continue
            es = original - {rem} | {add}
            used = sorted(set(itertools.chain.from_iterable(es)))
            if len(used) >= 13:
                raw = graph(len(used), [(used.index(a), used.index(b)) for a, b in es])
                key = match.canonical(raw)
                if key not in bank:
                    # Keep the same witness coordinates as the older Lean catalogue.
                    bank[key] = canon(raw)[0]
    return list(bank.values())


def pack(labels):
    return sum(v << (4 * i) for i, v in enumerate(labels))


class Matcher:
    def __init__(self, directory, workers):
        library = Path(directory) / "search.so"
        subprocess.run(
            [
                "c++",
                "-O3",
                "-std=c++20",
                "-shared",
                "-fPIC",
                *(
                    str(ROOT / "tools" / name)
                    for name in (
                        "half_complete.cpp",
                        "three_piece.cpp",
                        "batch_split.cpp",
                        "remainder_search.cpp",
                        "canonical.cpp",
                    )
                ),
                "-o",
                str(library),
            ],
            check=True,
        )
        self.lib = ctypes.CDLL(str(library))
        self.workers = workers

    def canonical(self, rows):
        n = len(rows)
        result = (ctypes.c_uint16 * n)()
        if not self.lib.canonical_graph(n, (ctypes.c_uint * n)(*rows), result):
            raise ValueError("canonical graph exceeds the supported width")
        return tuple(result)

    def batch(self, host, trees, residuals):
        n = len(host)

        def padded(items):
            return (ctypes.c_uint * (len(items) * n))(
                *(x for g in items for x in (*g, *(0,) * (n - len(g))))
            )

        pairs = len(trees) * len(residuals)
        out = (ctypes.c_uint64 * (2 * pairs))()
        self.lib.batch_split(
            n,
            padded([host]),
            len(trees),
            padded(trees),
            len(residuals),
            padded(residuals),
            self.workers,
            out,
        )
        return [
            [
                (
                    out[2 * (i * len(residuals) + j)],
                    out[2 * (i * len(residuals) + j) + 1],
                )
                for j in range(len(residuals))
            ]
            for i in range(len(trees))
        ]

    def three(self, t, s):
        array, labels = ctypes.c_uint * 15, ctypes.c_int * 15
        f, g, h = labels(), labels(), labels()
        for budget in (200, 2000, 20000):
            if self.lib.three_piece(
                15,
                array(*half(15)),
                array(*t),
                array(*s),
                array(*half(11)),
                f,
                g,
                h,
                budget,
            ):
                rest = list(half(15))
                for i, j in edges(t):
                    x, y = f[i], f[j]
                    rest[x] ^= 1 << y
                    rest[y] ^= 1 << x
                return (
                    tuple(rest),
                    (pack(f), pack(range(15))),
                    [(0, pack(g[:13]), pack(h[:11]))],
                )
        return None


def greedy(choices, masks, wanted):
    while choices and wanted:
        best = max(choices, key=lambda j: (masks[j] & wanted).bit_count())
        hit = masks[best] & wanted
        if not hit:
            break
        wanted ^= hit
        choices.remove(best)
        yield best, hit


def search(trees, workers=12):
    with TemporaryDirectory() as directory:
        return portfolio(trees, Matcher(directory, workers))


def portfolio(trees, match):
    h = half(15)
    direct = [w for [w] in match.batch(h, trees[15], [half(13)])]
    bank = near_half(match)
    sample = random.Random(743).sample(
        [t for t, w in zip(trees[15], direct) if not w[0]], 24
    )
    fits = match.batch(h, sample, bank)
    ranked = sorted(
        range(len(bank)), key=lambda j: -sum(bool(row[j][0]) for row in fits)
    )
    prior = prior_hosts()
    full11 = (1 << len(trees[11])) - 1
    lower_bits = [support or full11 for _, support in prior]
    pool = sorted(range(len(prior)), key=lambda j: -lower_bits[j].bit_count())[:40]
    stock, support = [], []
    top = [{} for _ in direct]
    bits = [0] * len(top)
    for q, bx in enumerate(ranked):
        r = bank[bx]
        options = [j for j in pool if len(prior[j][0]) <= len(r)]
        fits = match.batch(r, trees[13], [prior[j][0] for j in options])
        rows = {}
        for j, row in enumerate(fits):
            valid = {idx: w for idx, w in zip(options, row) if w[0]}
            selected = list(greedy(list(valid), lower_bits, full11))
            if sum(hit for _, hit in selected) == full11:
                rows[j] = [(idx, *valid[idx]) for idx, _ in selected]
        mask = sum(1 << j for j in rows)
        stock.append((r, rows))
        support.append(mask)
        todo = [i for i, w in enumerate(direct) if not w[0] and mask & ~bits[i]]
        fits = match.batch(h, [trees[15][i] for i in todo], [r])
        for i, [w] in zip(todo, fits):
            if w[0]:
                top[i][q] = w
                bits[i] |= mask
    print(
        "All one-edge candidates:",
        len(stock),
        "additional shape pairs:",
        sum(b.bit_count() for b in bits),
        flush=True,
    )
    full13 = (1 << len(trees[13])) - 1
    # Keep the shared high-yield states. Spend the deeper search on the rows
    # nearest to being complete, retaining every successful complete repair.
    repaired = {}
    nearest = sorted(
        (i for i, row in enumerate(top) if row), key=lambda i: -bits[i].bit_count()
    )
    for i in nearest[:256]:
        extra = {}
        for j in range(len(trees[13])):
            if bits[i] >> j & 1:
                continue
            w = match.three(trees[15][i], trees[13][j])
            if w is None:
                break
            extra[j] = w
        else:
            repaired[i] = extra
    root = {}
    lower = {}
    for i, w in enumerate(direct):
        if w[0]:
            root[i] = {half(13): w}
            continue
        available = [q for q in top[i] if q < 96 or i in repaired]
        moves = {}
        for q, hit in greedy(available, support, full13):
            r, rows = stock[q]
            moves[r] = top[i][q]
            needed = lower.setdefault(r, {})
            for j in rows:
                if hit >> j & 1:
                    needed[j] = rows[j]
        for j, (r, top_map, child_moves) in repaired.get(i, {}).items():
            moves[r] = top_map
            lower.setdefault(r, {})[j] = child_moves
        root[i] = moves
    return root, lower, prior


if __name__ == "__main__":
    import argparse
    from tree_catalogue import catalogue

    parser = argparse.ArgumentParser(
        description="Test a specific pair against residual H11."
    )
    parser.add_argument("top", type=int, choices=range(7741), metavar="TOP_ID")
    parser.add_argument("smaller", type=int, choices=range(1301), metavar="NEXT_ID")
    parser.add_argument(
        "--limit", type=int, default=0, help="maximum placements, zero for exhaustive"
    )
    args = parser.parse_args()
    if not 0 <= args.limit < 2**64:
        parser.error("--limit is outside the supported range")
    ts, _ = catalogue(15)
    array, labels = ctypes.c_uint * 15, ctypes.c_int * 15
    with TemporaryDirectory() as directory:
        matcher = Matcher(directory, 1)
        f, g, h = labels(), labels(), labels()
        count = ctypes.c_uint64()
        result = matcher.lib.search_remainders(
            15,
            array(*half(15)),
            array(*ts[15][args.top]),
            array(*ts[13][args.smaller]),
            array(*half(11)),
            ctypes.c_uint64(args.limit),
            f,
            g,
            h,
            ctypes.byref(count),
        )
    print(
        {0: "exhaustive miss", 1: "witness", -1: "limit reached"}[result],
        "after",
        count.value,
        "top placements",
    )
    if result == 1:
        print("top", list(f), "next", list(g[:13]), "residual", list(h[:11]))
