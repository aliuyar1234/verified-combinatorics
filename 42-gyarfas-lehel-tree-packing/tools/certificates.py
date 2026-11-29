"""Discover parity packings; Lean rechecks every retained vertex map."""

import ctypes
import functools
import itertools
import os
import re
import random
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

from tree_catalogue import adjacent, catalogue, canon, code, edges, graph, half, mask, packed

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "lean/TreePacking/Certificates"
OUT.mkdir(exist_ok=True)
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 13
CATALOG_LIMIT = max(LIMIT, int(os.environ.get("TPC_CATALOG_LIMIT", LIMIT)))
probe = "--three-leaf-swaps" in sys.argv[2:]
if not 2 <= CATALOG_LIMIT <= (20 if probe else 16):
    raise SystemExit("choose an order from 2 through 16")
tmp = tempfile.TemporaryDirectory()
library = Path(tmp.name) / "match.so"
subprocess.run(
    [
        "c++",
        "-std=c++20",
        "-O3",
        "-shared",
        "-fPIC",
        str(ROOT / "tools/half_complete.cpp"),
        str(ROOT / "tools/three_piece.cpp"),
        "-o",
        str(library),
    ],
    check=True,
)
lib = ctypes.CDLL(str(library))
match = lib.split_graph


trees, growth = catalogue(CATALOG_LIMIT, three_leaves=probe)


@functools.lru_cache(maxsize=20000)
def degree_seq(g, n):
    return tuple(sorted((r.bit_count() for r in g), reverse=True)) + (0,) * (n - len(g))


@functools.lru_cache(maxsize=200000)
def degree_fit(h, t, r):
    if not h:
        return True
    d = h[0]
    for i, a in enumerate(t):
        if i and a == t[i - 1]:
            continue
        b = d - a
        if b not in r:
            continue
        j = r.index(b)
        if degree_fit(h[1:], t[:i] + t[i + 1 :], r[:j] + r[j + 1 :]):
            return True
    return False


@functools.lru_cache(maxsize=100000)
def split(h, t, r):
    n = len(h)
    if max(len(t), len(r)) > n:
        return None
    if not degree_fit(degree_seq(h, n), degree_seq(t, n), degree_seq(r, n)):
        return None
    inp = ctypes.c_uint * n
    out = ctypes.c_int * n
    a, b = out(), out()
    if match(n, inp(*h), inp(*t), inp(*r), a, b):
        return list(a[: len(t)]), list(b[: len(r)])
    return None


if probe:
    print(
        "order types candidate_hosts recursive_hosts half_is_recursive complementary_pairs"
    )

    def candidates(n):
        base = half(n)
        E = set(edges(base))
        yield base
        seen = {canon(base)[0]}
        for rm in sorted(E):
            for add in itertools.combinations(range(n), 2):
                if add in E:
                    continue
                r, _ = canon(graph(n, (E - {rm}) | {add}))
                if r in seen or not all(r):
                    continue
                seen.add(r)
                yield r

    valid = {0: [()], 1: [(0,)]}
    for n in range(2, LIMIT + 1):
        top = [t for t in trees[n] if sum(row.bit_count() == 1 for row in t) <= 3]
        good = []
        hworked = False
        total = 0
        for h in candidates(n):
            total += 1
            if all(any(split(h, t, r) for r in valid[n - 2]) for t in top):
                good.append(h)
                if h == half(n):
                    hworked = True
        valid[n] = good
        preceding = {canon(h)[0] for h in valid[n - 1]}
        pairs = 0
        for h in good:
            for v in range(n):
                if h[v].bit_count() != n - 1:
                    continue
                left = [u for u in range(n) if u != v]
                complement = graph(
                    n - 1,
                    [
                        (a, b)
                        for a, b in itertools.combinations(range(n - 1), 2)
                        if not adjacent(h, left[a], left[b])
                    ],
                )
                if canon(complement)[0] in preceding:
                    pairs += 1
                    break
        print(n, len(top), total, len(good), hworked, pairs, flush=True)
    sys.exit(0)


def three(h, t, s, r, budget):
    n = len(h)
    if max(len(t), len(s), len(r)) > n:
        return None
    inp, out = ctypes.c_uint * n, ctypes.c_int * n
    a, b, c = out(), out(), out()
    if lib.three_piece(n, inp(*h), inp(*t), inp(*s), inp(*r), a, b, c, budget):
        return list(a[: len(t)]), list(b[: len(s)]), list(c[: len(r)])
    return None


def placements(h, t):
    """Enumerate embeddings with one ordering for interchangeable leaf siblings."""
    m, k = len(h), len(t)
    order = [max(range(k), key=lambda i: t[i].bit_count())]
    parent = {}
    for i in order:
        sons = [j for j in range(k) if adjacent(t, i, j) and j not in order]
        sons.sort(key=lambda j: -t[j].bit_count())
        for j in sons:
            parent[j] = i
        order.extend(sons)
    f = [-1] * k

    def visit(d, free):
        if d == k:
            yield f[:]
            return
        i = order[d]
        choices = free if not d else free & h[f[parent[i]]]
        if d > 1 and t[i] == t[order[d - 1]]:
            choices &= ~((1 << (f[order[d - 1]] + 1)) - 1)
        while choices:
            bit = choices & -choices
            choices ^= bit
            v = bit.bit_length() - 1
            if h[v].bit_count() >= t[i].bit_count():
                f[i] = v
                yield from visit(d + 1, free ^ bit)

    yield from visit(0, (1 << m) - 1)


def remainders(h, t):
    seen = set()
    for f in placements(h, t):
        rest = list(h)
        for a, b in edges(t):
            x, y = f[a], f[b]
            rest[x] ^= 1 << y
            rest[y] ^= 1 << x
        active = [i for i, row in enumerate(rest) if row]
        if not active and len(t) == 3:
            active = [0]
        compressed = graph(
            len(active), [(active.index(a), active.index(b)) for a, b in edges(rest)]
        )
        residual, relabel = canon(compressed)
        if residual not in seen:
            seen.add(residual)
            yield residual, f, [active[relabel.index(i)] for i in range(len(active))]


# A state may be restricted to one known current tree. Each successful move
# embeds that tree and a previously certified residual graph into the host.
states = defaultdict(list)
proved = {}
universal = defaultdict(list)


def solve(k, h, fixed=None, lookahead=False):
    key = (k, h, fixed)
    if key in proved:
        return proved[key]
    if k <= 0:
        return 0
    rows = {}
    candidates = (
        [fixed]
        if fixed is not None
        else sorted(
            range(len(trees[k])), key=lambda i: -max(x.bit_count() for x in trees[k][i])
        )
    )
    for index, i in enumerate(candidates):
        if lookahead and k >= 12 and (index % 10 == 0 or index > 525 and k == 12):
            print("checking", k, index, "of", len(candidates), flush=True)
        t = trees[k][i]
        nextk = max(0, k - 2)
        choices = universal[nextk]
        for idx, r in choices:
            fit = split(h, t, r)
            if fit:
                rows[i] = [(idx, *fit)]
                break
        else:
            # Newly proved subproblems are retained and reusable by later hosts.
            residuals = []
            # Limit speculative searches for universal subhosts. The retained
            # proof is always a list of complete positive witnesses.
            rgen = remainders(h, t)
            if k >= 8:
                rgen = itertools.islice(rgen, 160 if lookahead else 12)
            for r, f, g in rgen:
                if nextk and (
                    len(r) < nextk or max(x.bit_count() for x in r) < nextk - 1
                ):
                    continue
                residuals.append((r, f, g))
                child = solve(nextk, r)
                if child is not None:
                    rows[i] = [(child, f, g)]
                    break
                if len(residuals) >= (
                    3 if k >= 10 and not lookahead else 15 if k >= 12 else 80
                ):
                    break
            if i not in rows:
                if not lookahead:
                    proved[key] = None
                    return None
                conditional = []
                if k >= 12:
                    print("lookahead", k, i, flush=True)
                all_remainders = remainders(h, t)
                cache = []

                def replay():
                    yield from cache
                    for placement in all_remainders:
                        cache.append(placement)
                        yield placement

                for j, s in enumerate(trees[nextk]):
                    for r, f, g in replay():
                        if len(r) < nextk or max(x.bit_count() for x in r) < max(
                            x.bit_count() for x in s
                        ):
                            continue
                        child = solve(nextk, r, j)
                        if child is not None:
                            conditional.append((child, f, g))
                            break
                    else:
                        raise ValueError(("uncovered pair", k, i, j))
                rows[i] = conditional
    idx = len(states[k])
    states[k].append((h, fixed, rows))
    proved[key] = idx
    if fixed is None:
        universal[k].append((idx, h))
    return idx


def neighbors_of_half(k):
    # One relocated edge, on up to two extra host vertices.
    h = half(k)
    old = set(edges(h))
    result = set()
    for ab in old:
        for u, v in itertools.combinations(range(k + 2), 2):
            if (u, v) in old:
                continue
            es = old.difference([ab]) | {(u, v)}
            active = sorted(set(itertools.chain.from_iterable(es)))
            if len(active) < k:
                continue
            g = graph(len(active), [(active.index(a), active.index(b)) for a, b in es])
            result.add(canon(g)[0])
    return sorted(result, key=lambda r: (len(r), r))


@functools.lru_cache(maxsize=100000)
def admits_stars(h, k):
    """Necessary condition for a host to accept every continuation."""
    if k <= 1:
        return True
    for center, row in enumerate(h):
        if row.bit_count() < k - 1:
            continue
        neighbors = [v for v in range(len(h)) if adjacent(h, center, v)]
        for leaves in itertools.combinations(neighbors, k - 1):
            rem = list(h)
            for v in leaves:
                rem[center] ^= 1 << v
                rem[v] ^= 1 << center
            if admits_stars(tuple(rem), k - 2):
                return True
    return False


def deep_repair(k, cache, j):
    """Promote a grandchild using lookahead inside that grandchild."""
    m = k - 2
    small_order = k - 4
    small = trees[m][j]
    options = {}
    for h1, f1, g1 in cache:
        if len(h1) < m or max(r.bit_count() for r in h1) < max(
            r.bit_count() for r in small
        ):
            continue
        for h2, f2, g2 in remainders(h1, small):
            if len(h2) < small_order or not admits_stars(h2, small_order):
                continue
            options.setdefault(h2, (h1, f1, g1, f2, g2))

    def score(h2):
        return sum(
            any(split(h2, t, r) for _, r in universal[small_order - 2])
            for t in trees[small_order]
        )

    for h2 in sorted(options, key=score, reverse=True):
        proved.pop((small_order, h2, None), None)
        try:
            grand = solve(small_order, h2, lookahead=True)
        except ValueError:
            continue
        if grand is not None:
            h1, f1, g1, f2, g2 = options[h2]
            child = len(states[m])
            states[m].append((h1, j, {j: [(grand, f2, g2)]}))
            proved[m, h1, j] = child
            return child, f1, g1
    raise ValueError(("uncovered pair", k, j))


def portfolio(k, h):
    m = k - 2
    candidates = neighbors_of_half(m)
    rng = random.Random(743 + k)
    rng.shuffle(candidates)
    # A shared residual is worth exploring when many of the larger trees
    # leave a copy of it. Select a small set by sampling the actual catalogue.
    unhandled = [i for i, t in enumerate(trees[k]) if not split(h, t, half(m))]
    sample = rng.sample(unhandled, min(len(unhandled), 32))
    candidates = sorted(
        candidates,
        key=lambda r: -sum(split(h, trees[k][i], r) is not None for i in sample),
    )
    bank = []

    def analyse(r, ids=None):
        moves = {}
        for j in range(len(trees[m])) if ids is None else ids:
            cached = proved.get((m, r, j))
            if cached is not None:
                moves[j] = cached
                continue
            s = trees[m][j]
            for child, base in universal[m - 2]:
                fit = split(r, s, base)
                if fit:
                    key = (m, r, j)
                    idx = proved.get(key)
                    if idx is None:
                        idx = len(states[m])
                        states[m].append((r, j, {j: [(child, *fit)]}))
                        proved[key] = idx
                    moves[j] = idx
                    break
        return moves

    rows = {}
    previous = -1
    if os.environ.get("TPC_PARTIAL_IN"):
        import pickle

        with open(os.environ["TPC_PARTIAL_IN"], "rb") as stream:
            saved, rows, bank, previous = pickle.load(stream)
        states.clear()
        states.update(saved)
        for q, part in states.items():
            for idx, (r, fixed, _) in enumerate(part):
                proved[q, r, fixed] = idx
            universal[q] = [
                (idx, r) for idx, (r, fixed, _) in enumerate(part) if fixed is None
            ]
    for i, t in enumerate(trees[k]):
        if i in rows:
            continue
        if i and i % 100 == 0 and os.environ.get("TPC_PARTIAL_OUT"):
            import pickle

            path = os.environ["TPC_PARTIAL_OUT"]
            with open(path + ".new", "wb") as stream:
                pickle.dump((states, rows, bank, i - 1), stream)
            os.replace(path + ".new", path)
        for idx, base in universal[m]:
            fit = split(h, t, base)
            if fit:
                rows[i] = [(idx, *fit)]
                break
        if i in rows:
            continue
        result = {}

        def add(moves, f, g):
            for j, idx in moves.items():
                if j not in result:
                    result[j] = (idx, f, g)

        for r, moves in bank:
            fit = split(h, t, r)
            if fit:
                add(moves, *fit)
            if len(result) == len(trees[m]):
                break
        if len(result) < len(trees[m]):
            for r in candidates[:80]:
                if any(r == old for old, _ in bank):
                    continue
                fit = split(h, t, r)
                if fit:
                    moves = analyse(r)
                    bank.append((r, moves))
                    add(moves, *fit)
                if len(result) == len(trees[m]):
                    break
        if len(result) < len(trees[m]):
            print("repair", k, i, len(result), "of", len(trees[m]), flush=True)
            cache = []
            source = remainders(h, t)
            local_tested = set()
            for j in sorted(
                range(len(trees[m])),
                key=lambda q: -max(row.bit_count() for row in trees[m][q]),
            ):
                s = trees[m][j]
                if j in result:
                    continue
                patched = patch_moves.get((k, i, j))
                if patched is not None:
                    result[j] = patched
                    continue
                direct = False
                for budget in [32, 256]:
                    for baseidx, base in universal[m - 2]:
                        placement = three(h, t, s, base, budget)
                        if placement:
                            f, sg, rg = placement
                            rest = graph(
                                len(h),
                                set(edges(h))
                                - {tuple(sorted((f[a], f[b]))) for a, b in edges(t)},
                            )
                            key = (m, rest, j)
                            child = proved.get(key)
                            if child is None:
                                child = len(states[m])
                                states[m].append((rest, j, {j: [(baseidx, sg, rg)]}))
                                proved[key] = child
                            identity = list(range(len(h)))
                            result[j] = (child, f, identity)
                            if (
                                rest not in local_tested
                                and len(trees[m]) - len(result) > 8
                                and len(local_tested) < 24
                            ):
                                local_tested.add(rest)
                                missing = [
                                    q for q in range(len(trees[m])) if q not in result
                                ]
                                extra = analyse(rest, missing)
                                add(extra, f, identity)
                            direct = True
                            break
                    if direct:
                        break
                if direct:
                    continue

                def replay():
                    yield from cache
                    for z in source:
                        cache.append(z)
                        yield z

                for r, f, g in replay():
                    if len(r) < m or max(x.bit_count() for x in r) < max(
                        x.bit_count() for x in s
                    ):
                        continue
                    idx = solve(m, r, j)
                    if idx is not None:
                        result[j] = (idx, f, g)
                        if len(bank) < 160 and not any(r == old for old, _ in bank):
                            moves = analyse(r)
                            bank.append((r, moves))
                            add(moves, f, g)
                        break
                else:
                    result[j] = deep_repair(k, cache, j)
        rows[i] = [result[j] for j in range(len(trees[m]))]
        if i % 10 == 0:
            print("portfolio", k, i, "bank", len(bank), flush=True)
    idx = len(states[k])
    states[k].append((h, None, rows))
    universal[k].append((idx, h))
    return idx


patch_moves = {}
states[0] = [((), None, {})]
universal[0] = [(0, ())]
roots = {0: 0}
if os.environ.get("TPC_RESUME"):
    import pickle

    with open(os.environ["TPC_RESUME"], "rb") as stream:
        checkpoint = pickle.load(stream)
        states, roots = checkpoint[:2]
        if len(checkpoint) > 2:
            patch_moves = checkpoint[2]
    for k, part in states.items():
        for j, (h, fixed, rows) in enumerate(part):
            proved[k, h, fixed] = j
        universal[k] = [(j, h) for j, (h, fixed, _) in enumerate(part) if fixed is None]

for k in range(1, LIMIT + 1):
    if k in roots or (
        os.environ.get("TPC_PARITY") and k % 2 != int(os.environ["TPC_PARITY"])
    ):
        continue
    roots[k] = portfolio(k, half(k)) if k >= 13 else solve(k, half(k), lookahead=True)
    if os.environ.get("TPC_SAVE"):
        import pickle

        with open(os.environ["TPC_SAVE"] + str(k), "wb") as stream:
            pickle.dump((states, roots), stream)
    print(
        "half",
        k,
        "states per order",
        [len(states[j]) for j in range(k + 1)],
        flush=True,
    )

if os.environ.get("TPC_DISCOVERY_ONLY"):
    sys.exit(0)


def arr(xs):
    return "(Array.mk [" + ",".join(map(str, xs)) + "])"


generated = set()


def emit(name, imports, body):
    generated.add(name)
    content = "".join("import TreePacking." + x + "\n" for x in imports)
    content += "\n-- Generated by tools/certificates.py.\nnamespace TreePacking.Catalog.Data\n\n"
    content += "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
    (OUT / (name + ".lean")).write_text(
        content + body + "\nend TreePacking.Catalog.Data\n"
    )


# Merge states with the same host. A bit in support selects a tree for which
# this host has a witness. Multiple lookahead branches can share that proof.
newstates = {}
renumber = {}
for k in sorted(states):
    groups = {}
    for ix, (h, fixed, rows) in enumerate(states[k]):
        ix2, combined = groups.setdefault(h, (len(groups), {}))
        renumber[k, ix] = ix2
        for i, moves in rows.items():
            converted = [(renumber[max(0, k - 2), j], f, g) for j, f, g in moves]
            if i not in combined or len(converted) < len(combined[i]):
                combined[i] = converted
    newstates[k] = [
        (
            h,
            0 if k == 0 or len(rows) == len(trees[k]) else sum(1 << i for i in rows),
            rows,
        )
        for h, (_, rows) in groups.items()
    ]
    roots[k] = renumber[k, roots[k]]
states = newstates

# Check later discoveries against earlier top trees. These are additional
# positive moves into hosts whose lower cases already have certificates.
if LIMIT >= 14:
    order = LIMIT
    m = order - 2
    allbits = (1 << len(trees[m])) - 1
    pool = sorted(
        range(len(states[m])), key=lambda i: -(states[m][i][1] or allbits).bit_count()
    )[:384]
    for h, _, rs in states[order]:
        for i, moves in rs.items():
            if len(moves) <= 1:
                continue
            existing = {ch for ch, _, _ in moves}
            for ch in pool:
                if ch in existing:
                    continue
                residual, support, _ = states[m][ch]
                fit = split(h, trees[order][i], residual)
                if fit:
                    moves.append((ch, *fit))
                    if not support:
                        break

# Keep just the branches used by a root. A host may advertise extra valid
# tree types; a cover can choose any child whose advertised set contains the
# next tree. Greedy set cover only makes the retained certificate smaller.
needed = defaultdict(int)
for k, ix in roots.items():
    needed[k, ix] = (1 << len(trees[k])) - 1
retained = {}
for k in reversed(range(1, LIMIT + 1)):
    m = max(0, k - 2)
    full = (1 << len(trees[m])) - 1
    for ix, (h, supp, rows) in enumerate(states[k]):
        demand = needed[k, ix]
        if not demand:
            continue
        kept = {}
        for i, moves in rows.items():
            if not demand & (1 << i):
                continue
            by_child = {}
            for child, f, g in moves:
                by_child.setdefault(child, (child, f, g))
            todo = full
            chain = []
            while todo:
                child = max(
                    by_child,
                    key=lambda j: (todo & (states[m][j][1] or full)).bit_count(),
                )
                supported = todo & (states[m][child][1] or full)
                if not supported:
                    raise ValueError(("incomplete coverage", k, ix, i))
                needed[m, child] |= supported
                todo ^= supported
                chain.append(by_child.pop(child))
            kept[i] = chain
        retained[k, ix] = kept
compact = {}
ids = {}
for k in range(LIMIT + 1):
    compact[k] = []
    for ix, (h, supp, rows) in enumerate(states[k]):
        demand = needed[k, ix]
        if not demand:
            continue
        ids[k, ix] = len(compact[k])
        rows = {
            i: [(ids[max(0, k - 2), j], f, g) for j, f, g in moves]
            for i, moves in retained.get((k, ix), {}).items()
        }
        compact[k].append(
            (h, 0 if demand == (1 << len(trees[k])) - 1 else demand, rows)
        )
    roots[k] = ids[k, roots[k]]
states = compact
print(
    "certificate by order (hosts, moves)",
    [
        (len(states[k]), sum(len(ms) for _, _, rs in states[k] for ms in rs.values()))
        for k in range(LIMIT + 1)
    ],
    flush=True,
)


def validate_moves():
    for k in range(1, LIMIT + 1):
        m = max(k - 2, 0)
        full = (1 << len(trees[m])) - 1
        for host, support, rs in states[k]:
            wanted = set(edges(host))
            allowed = sum(1 << i for i in rs)
            if allowed != (support or (1 << len(trees[k])) - 1):
                raise ValueError("host advertises an unsupported tree")
            for i, moves in rs.items():
                covered = 0
                for child, f, g in moves:
                    residual, child_mask, _ = states[m][child]
                    used = set()
                    for source, labels in ((trees[k][i], f), (residual, g)):
                        if len(labels) != len(source) or len(set(labels)) != len(
                            labels
                        ):
                            raise ValueError("invalid injection")
                        if not all(0 <= v < len(host) for v in labels):
                            raise ValueError("vertex outside host")
                        for a, b in edges(source):
                            e = tuple(sorted((labels[a], labels[b])))
                            if e in used:
                                raise ValueError("edge collision")
                            used.add(e)
                    if used != wanted:
                        raise ValueError("edge sets differ")
                    covered |= child_mask or full
                if covered != full:
                    raise ValueError("incomplete next-tree coverage")


validate_moves()


# Emit the actual tables with auditable, closed finite checks.
body = "def trees : Trees\n"
for k in range(1, CATALOG_LIMIT + 1):
    body += (
        f"  | {k} => ⟨{len(trees[k])},fun i => "
        + packed([mask(t) for t in trees[k]])
        + "⟩\n"
    )
body += "  | _ => ⟨1,fun _ => 0⟩\n\ntheorem positive (k) : 0 < (trees k).size := by\n  unfold trees; split <;> decide\n"
emit("Trees", ["Certificate"], body)
lengths = {}


def join(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return (
        f"(joinSegment (n := {sum(lengths[x] for x in names[:mid])}) (m := {sum(lengths[x] for x in names[mid:])}) "
        + join(names[:mid])
        + " "
        + join(names[mid:])
        + ")"
    )


for k in range(1, CATALOG_LIMIT):
    parts = []
    body = ""
    for lo in range(0, len(trees[k]), 4):
        n = min(4, len(trees[k]) - lo)
        data = arr(
            "⟨%s,%s⟩" % growth[k, i, a] for i in range(lo, lo + n) for a in range(k)
        )
        body += f"private def g{k}_{lo} : Array Growth := {data}\n"
        name = f"chunk{k}_{lo}"
        body += f"private theorem {name} : Segment (GrowthClaim trees {k}) {lo} {n} := growthBlock_sound (ws := g{k}_{lo}) (by decide +kernel)\n"
        parts.append(name)
        lengths[name] = n
    body += f"""theorem grow{k} (i : Fin (trees {k}).size) (a : Fin {k}) :
    ∃ j : Fin (trees {k + 1}).size, Nonempty (Transition {k} (bitEdge (trees {k})[i]) a (bitEdge (trees {k + 1})[j])) := by
  have allRows : Segment (GrowthClaim trees {k}) 0 (trees {k}).size := {join(parts)}
  have h := allRows i a
  simpa only [Nat.zero_add,getElem!_pos (trees {k}) i.val i.isLt,Fin.getElem_fin] using h
"""
    emit(f"Grow{k}", ["Certificates.Trees"], body)

body = f"""theorem input {{N}} {{T : Family N}} (lim : N ≤ {CATALOG_LIMIT}) (ht : ∀ i, (T i).IsTree) : Nonempty (Input T trees) := by
  apply makeInput trees positive (M := {CATALOG_LIMIT}) _ lim ht
  intro k hk hlim
"""
for k in range(1, CATALOG_LIMIT):
    body += f"  by_cases h : k = {k}\n  · subst k; exact grow{k}\n"
body += "  omega\n"
emit("Input", [f"Certificates.Grow{k}" for k in range(1, CATALOG_LIMIT)], body)


def host_lookup(hosts, start=0):
    if len(hosts) <= 8:
        data = arr("⟨%d,%d,%d⟩" % (len(h), mask(h), support) for h, support, _ in hosts)
        return f"({data} : Array Host)[i-{start}]!"
    mid = len(hosts) // 2
    return (
        f"(if i < {start + mid} then "
        + host_lookup(hosts[:mid], start)
        + " else "
        + host_lookup(hosts[mid:], start + mid)
        + ")"
    )


def coverjoin(parts):
    if len(parts) == 1:
        return parts[0]
    mid = len(parts) // 2
    a, left = coverjoin(parts[:mid])
    b, right = coverjoin(parts[mid:])
    return a | b, f"(joinCovers (a := {a}) (b := {b}) {left} {right})"


def entries(k, h, rows):
    items = []
    for i, moves in sorted(rows.items()):
        triples = []
        for child, f, g in moves:
            color = mask(graph(len(h), [(f[a], f[b]) for a, b in edges(trees[k][i])]))
            triples.append("⟨%s,%s,%s,%s⟩" % (child, code(f), code(g), color))
        row = (
            ".single " + triples[0]
            if len(moves) == 1
            else ".cover [" + ",".join(dict.fromkeys(triples)) + "]"
        )
        items.append((i, f"⟨{i},{row}⟩"))
    return items


for k in range(LIMIT + 1):
    hosts = states[k]
    prev = max(0, k - 2)
    body = ""

    # Name the lookup subtrees so the elaborator can check them separately.
    def named_lookup(off, hs):
        if len(hs) <= 32:
            name = f"lookup{k}_{off}"
            body_lines.append(
                f"private def {name} (i : Nat) : Host := " + host_lookup(hs, off) + "\n"
            )
            return name + " i"
        mid = len(hs) // 2
        return (
            f"(if i < {off + mid} then "
            + named_lookup(off, hs[:mid])
            + " else "
            + named_lookup(off + mid, hs[mid:])
            + ")"
        )

    body_lines = []
    lookup = named_lookup(0, hosts)
    body = (
        "".join(body_lines)
        + f"def hosts{k} : Hosts := ⟨{len(hosts)},fun i => "
        + lookup
        + "⟩\n"
    )
    body += f"abbrev At{k} {{N}} {{T : Family N}} (I : Input T trees) (j : Nat) := Allowed (hosts{k}.get j) (I.id {k}) → Can I {k} (hosts{k}.get j)\n"
    if not k:
        body += "theorem level0 {N} {T : Family N} (I : Input T trees) (j : Fin hosts0.size) : At0 I j := fun _ => ⟨empty T _ _⟩\n"
        emit("Level0", ["Certificates.Trees"], body)
        continue
    independent = LIMIT >= 14 and k >= 12 and k % 2 == 0
    host_dep = (
        f"Certificates.Host{prev}" if independent else f"Certificates.Level{prev}"
    )
    emit(f"Host{k}", [host_dep], body)
    modules = []
    chunks = []
    # A shard exports one interval of verified hosts; separate files bound
    # elaboration memory and allow Lake to check the intervals independently.
    groups = []
    start = 0
    work = 0
    for i, (_, _, rs) in enumerate(hosts):
        weight = sum(len(ms) for ms in rs.values())
        if i > start and (work + weight > 600 or i - start >= 128):
            groups.append((start, i - start))
            start = i
            work = 0
        work += weight
    groups.append((start, len(hosts) - start))
    for start, count in groups:
        body = ""
        leaves = []
        supplements = []
        ix = start
        while ix < start + count:
            h, support, rows = hosts[ix]
            items = entries(k, h, rows)
            if sum(len(ms) for ms in rows.values()) <= 12:
                first = ix
                batch = []
                weight = 0
                while ix < start + count and len(batch) < 12:
                    h, _, rs = hosts[ix]
                    cost = sum(len(ms) for ms in rs.values())
                    if weight + cost > 40 or cost > 12:
                        break
                    batch.append(
                        "[" + ",".join(entry for _, entry in entries(k, h, rs)) + "]"
                    )
                    weight += cost
                    ix += 1
                leaf = f"batch{k}_{first}"
                body += (
                    f"private def batchRows{k}_{first} : Array (List Item) := "
                    + arr(batch)
                    + "\n"
                )
                body += f"private theorem {leaf} {{N}} {{T : Family N}} (I : Input T trees) : Segment (At{k} I) {first} {len(batch)} := stateInterval I (by decide) hosts{k} hosts{prev} {first} {len(batch)} batchRows{k}_{first} (by decide +kernel) (level{prev} I)\n"
                leaves.append(f"({leaf} I)")
                lengths[leaves[-1]] = len(batch)
                continue
            parts = []
            cut = k >= 14 and sum(len(ms) for ms in rows.values()) > 1500
            group_parts = []
            group_body = ""
            weight = 0
            group_modules = []
            for off in range(0, len(items), 8):
                block = items[off : off + 8]
                bits = sum(1 << i for i, _ in block)
                lit = "[" + ",".join(entry for _, entry in block) + "]"
                name = f"part{k}_{ix}_{off}"
                check = f"private def items{k}_{ix}_{off} : List Item := {lit}\n"
                check += f"private theorem {name} : Covers trees {k} (hosts{k}.get {ix}) hosts{prev} {bits} := itemBlock items{k}_{ix}_{off} (by decide +kernel) (by decide +kernel)\n"
                if not cut:
                    parts.append((bits, name))
                    body += check
                    continue
                group_body += check
                group_parts.append((bits, name))
                weight += sum(len(rows[i]) for i, _ in block)
                if weight >= 600 or off + 8 >= len(items):
                    group_bits, group_proof = coverjoin(group_parts)
                    public = f"cover{k}_{ix}_{off}"
                    group_body += f"theorem {public} : Covers trees {k} (hosts{k}.get {ix}) hosts{prev} {group_bits} := {group_proof}\n"
                    mod = f"Cover{k}Host{ix}At{off}"
                    deps = (
                        [f"Certificates.Host{k}"]
                        if len(group_modules) < 4
                        else [group_modules[-4]]
                    )
                    emit(mod, deps, group_body)
                    group_modules.append("Certificates." + mod)
                    supplements.append("Certificates." + mod)
                    parts.append((group_bits, public))
                    group_parts = []
                    group_body = ""
                    weight = 0
            _, proof = coverjoin(parts)
            leaf = f"leaf{k}_{ix}"
            body += f"private theorem {leaf} {{N}} {{T : Family N}} (I : Input T trees) : Segment (At{k} I) {ix} 1 :=\n  oneSegment (checkedLevel I (by decide) (hosts{k}.get {ix}) hosts{prev} {proof} (level{prev} I))\n"
            leaves.append(f"({leaf} I)")
            lengths[leaves[-1]] = 1
            ix += 1
        name = f"interval{k}_{start}"
        body += f"theorem {name} {{N}} {{T : Family N}} (I : Input T trees) : Segment (At{k} I) {start} {count} := {join(leaves)}\n"
        chunks.append(f"({name} I)")
        lengths[chunks[-1]] = count
        mod = f"Pack{k}Part{start}"
        modules.append("Certificates." + mod)
        lanes = 8 if independent else 4
        deps = (
            [f"Certificates.Host{k}"]
            + ([f"Certificates.Level{prev}"] if independent else [])
            if len(modules) <= lanes
            else [modules[-lanes - 1]]
        )
        emit(mod, deps + supplements, body)
    body = f"""theorem level{k} {{N}} {{T : Family N}} (I : Input T trees) (j : Fin hosts{k}.size) : At{k} I j := by
  have allStates : Segment (At{k} I) 0 hosts{k}.size := {join(chunks)}
  simpa only [Nat.zero_add] using allStates j
"""
    emit(f"Level{k}", modules, body)

body = ""
for k in range(3, LIMIT + 1):
    h, g = half(k), half(k - 1)
    dest = mask(graph(k, itertools.combinations(range(k), 2)))
    body += f"""theorem order{k} : Target_TPC_Order {k} := by
  intro T ht
  obtain ⟨I⟩ := input (by decide) ht
  obtain ⟨l⟩ := level{k} I ⟨{roots[k]},by decide⟩ (Or.inl rfl)
  obtain ⟨r⟩ := level{k - 1} I ⟨{roots[k - 1]},by decide⟩ (Or.inl rfl)
  obtain ⟨p⟩ := combine (m := {k}) (h := {dest}) (color := {mask(h)}) l r
    id (fun x => {k - 2} - x) (by decide) (by decide) (by decide) (by decide)
  exact finish p (by decide)
"""
emit(
    "Orders",
    [
        "Certificates.Input",
        f"Certificates.Level{LIMIT}",
        f"Certificates.Level{LIMIT - 1}",
    ],
    body,
)

# The packing proof needs only a forward embedding. These size certificates
# also establish that every catalogue embedding is an isomorphism.
body = ""
checks = []
for k in range(1, CATALOG_LIMIT + 1):
    name = f"size{k}"
    predicate = f"(fun i => leftover {k - 1} (trees {k})[i]! = 0)"
    parts = []
    for lo in range(0, len(trees[k]), 32):
        count = min(32, len(trees[k]) - lo)
        part = f"bitCount{k}_{lo}"
        body += f"private theorem {part} : Segment {predicate} {lo} {count} := by\n"
        body += f"  have h : allBelow (fun i => leftover {k - 1} (trees {k})[{lo}+i]! == 0) {count} = true := by decide +kernel\n"
        body += "  exact fun i => eq_of_beq (allBelow_spec h i.isLt)\n"
        lengths[part] = count
        parts.append(part)
    body += f"private theorem {name} (j : Fin (trees {k}).size) : leftover {k - 1} (trees {k})[j] = 0 := by\n"
    body += (
        f"  have allRows : Segment {predicate} 0 (trees {k}).size := {join(parts)}\n"
    )
    body += f"  simpa only [Nat.zero_add,Fin.getElem_fin,getElem!_pos (trees {k}) j.val j.isLt] using allRows j\n"
body += f"""theorem catalogueIsomorphism {{k : Nat}} (le : k ≤ {CATALOG_LIMIT}) (g : FinGraph k) (ht : g.IsTree) :
    ∃ j : Fin (trees k).size, Nonempty (IsoCopy g (bitEdge (trees k)[j])) := by
  have transitions : ∀ m, 0 < m → m < {CATALOG_LIMIT} → ∀ (i : Fin (trees m).size) (a : Fin m),
      ∃ j : Fin (trees (m+1)).size, Nonempty (Transition m (bitEdge (trees m)[i]) a (bitEdge (trees (m+1))[j])) := by
    intro m pos bound
"""
for k in range(1, CATALOG_LIMIT):
    body += f"    by_cases eq : m={k}\n    · subst m; exact grow{k}\n"
body += "    omega\n"
body += """  obtain ⟨j,⟨c⟩⟩ := classify (fun m => (trees m).size) (fun m i => bitEdge (trees m)[i])
    ⟨0,positive 1⟩ transitions le g ht
  refine ⟨j,isomorphismOfCopy ht c (by omega) ?_⟩
  have pos := ht.2
"""
for k in range(1, CATALOG_LIMIT + 1):
    body += f"  by_cases eq : k={k}\n  · subst k; exact size{k} j\n"
body += "  omega\n"
emit("CatalogueIso", ["Isomorphism", "Certificates.Input"], body)

for filename in OUT.glob("*.lean"):
    if (
        filename.stem not in generated
        and "-- Generated by tools/certificates.py." in filename.read_text()
    ):
        filename.unlink()

# Refresh only the generated export block. The hand-written base cases and
# path theorem live in Solution.lean outside these markers.
solution = ROOT / "lean/TreePacking/Solution.lean"
head, block = solution.read_text().split(
    "-- Exact-order exports generated by tools/certificates.py."
)
_, tail = block.split("-- End of generated exact orders.")
aliases = []
for k in range(3, LIMIT + 1):
    target = f"Target_TPC_{k}" if 9 <= k <= 14 else f"Target_TPC_Order {k}"
    aliases.append(f"theorem tpc_order_{k} : {target} := Catalog.Data.order{k}")
bound = [
    f"theorem tpc_order_le_{LIMIT} {{n : Nat}} (h : n ≤ {LIMIT}) : Target_TPC_Order n := by"
]
for k in range(LIMIT):
    bound.append(f"  by_cases e{k} : n = {k}")
    bound.append(f"  · subst n; exact tpc_order_{k}")
bound += [f"  have e : n = {LIMIT} := by omega", f"  subst n; exact tpc_order_{LIMIT}"]
aliases.append("\n".join(bound))
for n in range(13, LIMIT):
    aliases.append(
        f"theorem tpc_order_le_{n} {{m : Nat}} (h : m ≤ {n}) : Target_TPC_Order m := "
        f"tpc_order_le_{LIMIT} (by omega)"
    )
solution.write_text(
    head
    + "-- Exact-order exports generated by tools/certificates.py.\n"
    + "\n\n".join(aliases)
    + "\n\n-- End of generated exact orders."
    + tail
)

audit = ROOT / "lean/Verify.lean"
extra = audit.read_text().split("open Lean in", 1)
report = ["import Lean", "import TreePacking.Solution", ""]
for path in sorted((ROOT / "lean/TreePacking").rglob("*.lean")):
    text = path.read_text()
    namespace = re.search(r"^namespace (\S+)$", text, re.M)
    if namespace:
        report.extend(
            "#print axioms " + namespace[1] + "." + name
            for name in re.findall(r"^theorem (\w+)", text, re.M)
        )
if len(extra) == 2:
    report.append("\nopen Lean in" + extra[1])
audit.write_text("\n".join(report).rstrip() + "\n")
