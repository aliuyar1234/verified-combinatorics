"""Test a zero-rooted core followed by an arbitrary pendant path."""

def shapes(n):
    if n == 1:
        yield "point", (), [], []
        return
    yield "path", (n - 1,), [(i, i + 1) for i in range(n - 1)], [(0, list(range(1, n)))]
    # Each vector lists bridge lengths first and pendant lengths second.
    layouts = [
        ("spider3", [], [3]), ("spider4", [], [4]), ("spider5", [], [5]),
        ("double33", [(0, 1)], [2, 2]), ("double43", [(0, 1)], [3, 2]),
        ("triple333", [(0, 1), (1, 2)], [2, 1, 2])]
    for name, bridges, counts in layouts:
        parts = len(bridges) + sum(counts)
        if n - 1 < parts:
            continue
        def compositions(total, slots):
            if slots == 1:
                yield (total,)
            else:
                for first in range(1, total - slots + 2):
                    for rest in compositions(total - first, slots - 1):
                        yield (first,) + rest
        for lengths in compositions(n - 1, parts):
            pos = len(bridges)
            groups = []
            for count in counts:
                groups.append(lengths[pos:pos + count])
                pos += count
            if any(g != tuple(sorted(g)) for g in groups):
                continue
            if name == "double33" and groups[0] > groups[-1]:
                continue
            if name == "triple333" and (lengths[0], groups[0]) > (lengths[1], groups[-1]):
                continue
            new = len(counts)
            edges, legs = [], []
            for i, (left, right) in enumerate(bridges):
                middle = list(range(new, new + lengths[i] - 1))
                new += len(middle)
                chain = [left] + middle + [right]
                edges.extend(zip(chain, chain[1:]))
            for root, group in enumerate(groups):
                for length in group:
                    leg = list(range(new, new + length))
                    new += length
                    edges.extend(zip([root] + leg, leg))
                    legs.append((root, leg))
            assert new == n
            yield name, lengths, edges, legs


class SearchLimit(Exception):
    """The search budget ended before this root was decided."""


def rooted_labeling(edges, root, budget=None, accept=None, *, root_value=0):
    # Assign edges in descending weight. Each candidate places either one
    # or two unused labels, or confirms an already-labeled edge.
    q = len(edges)
    f = {root: root_value}
    used = {root_value}
    remaining = set(range(q))
    visits = 0
    def search(weight):
        nonlocal visits
        visits += 1
        if budget is not None and visits > budget:
            raise SearchLimit
        if weight == 0:
            return f.copy() if accept is None or accept(f) else None
        # Both endpoints may already have been assigned by other edges.
        # Those weights are forced and can expose a collision immediately.
        forced = {}
        for i in remaining:
            u, v = edges[i]
            if u in f and v in f:
                w = abs(f[u] - f[v])
                if w > weight or w in forced:
                    return None
                forced[w] = i
        candidates = (forced[weight],) if weight in forced else sorted(remaining)
        for i in candidates:
            u, v = edges[i]
            for a, b in ((u, v), (v, u)):
                if a in f:
                    choices = [f[a]]
                elif b in f:
                    choices = [f[b] - weight]
                else:
                    choices = range(q + 1 - weight)
                for x in choices:
                    y = x + weight
                    if not 0 <= x < y <= q:
                        continue
                    if (a not in f and x in used) or (b in f and f[b] != y) or (b not in f and y in used):
                        continue
                    fresh = [(vtx, val) for vtx, val in ((a, x), (b, y)) if vtx not in f]
                    for vtx, val in fresh:
                        f[vtx] = val
                        used.add(val)
                    remaining.remove(i)
                    result = search(weight - 1)
                    if result is not None:
                        return result
                    remaining.add(i)
                    for vtx, val in fresh:
                        del f[vtx]
                        used.remove(val)
        return None
    return search(q)


def check(f, edges, n):
    assert sorted(f.values()) == list(range(n))
    assert sorted(abs(f[u] - f[v]) for u, v in edges) == list(range(1, n))


def main():
    from collections import Counter
    counts = Counter()
    failed = []
    for n in range(1, 17):
        for name, lengths, edges, legs in shapes(n):
            counts[name, "total"] += 1
            if not legs:
                check({0: 0}, edges, n)
                counts[name, "success"] += 1
                continue
            for root, leg in sorted(legs, key=lambda pair: -len(pair[1])):
                removed = set(leg)
                core = [(u, v) for u, v in edges if u not in removed and v not in removed]
                f = rooted_labeling(core, root)
                if f is None:
                    continue
                check(f, core, n - len(leg))
                for v in leg:
                    size = len(f)
                    f = {u: size - x for u, x in f.items()}
                    f[v] = 0
                check(f, edges, n)
                counts[name, "success"] += 1
                break
            else:
                failed.append((n, name, lengths))
    for name in sorted({k[0] for k in counts}):
        print(name, counts[name, "success"], "/", counts[name, "total"])
    print("failures", len(failed))
    for row in failed:
        print(*row)


if __name__ == "__main__":
    main()
