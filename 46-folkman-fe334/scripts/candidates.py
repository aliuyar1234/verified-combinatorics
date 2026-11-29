"""Reconstruct the published graphs and emit the exact triangle-coloring CNF."""

import argparse


def connection(n, generator):
    values = {1}
    current = generator % n
    while current not in values:
        values.add(current)
        current = (current * generator) % n
    assert current == 1 and n - 1 in values
    return values


def graph(name):
    n, steps = {
        "127": (127, connection(127, 5)),
        "785": (785, connection(785, 53)),
        "786": (785, connection(785, 53)),
        "941": (941, {pow(i, 5, 941) for i in range(1, 941)}),
    }[name]
    neighbors = [{(v + d) % n for d in steps} for v in range(n)]
    if name == "786":
        more = {x for x in range(62) if x % 3 != 2}
        more.update(
            [
                63,
                66,
                69,
                201,
                204,
                207,
                210,
                213,
                216,
                219,
                222,
                225,
                416,
                419,
                422,
                630,
                642,
                645,
            ]
        )
        neighbors.append(more)
        for v in more:
            neighbors[v].add(n)
    return neighbors


def audit(name, cnf=None, delete=()):
    ns = graph(name)
    for v in delete:
        for j in ns[v]:
            ns[j].remove(v)
        ns[v].clear()
    edges = {(i, j): 0 for i, row in enumerate(ns) for j in sorted(row) if i < j}
    edges = {edge: k for k, edge in enumerate(edges, 1)}
    ts = 0
    for i, j in edges:
        common = {k for k in ns[i] & ns[j] if k > j}
        for k in common:
            if common & ns[k]:
                raise ValueError("K4")
        ts += len(common)
    print(
        name, "deleted", list(delete), "edges", len(edges), "triangles", ts, "K4-free"
    )
    if cnf:
        with open(cnf, "w") as f:
            print("p cnf", len(edges), 2 * ts + 1, file=f)
            print("1 0", file=f)  # Interchanging red and blue preserves solutions.
            for (i, j), a in edges.items():
                for k in sorted(ns[i] & ns[j]):
                    if k <= j:
                        continue
                    b, c = edges[i, k], edges[j, k]
                    print(a, b, c, 0, file=f)
                    print(-a, -b, -c, 0, file=f)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("graph", choices=["127", "785", "786", "941"])
    p.add_argument("--cnf")
    p.add_argument("--delete", type=int, nargs="*", default=[])
    a = p.parse_args()
    audit(a.graph, a.cnf, a.delete)
