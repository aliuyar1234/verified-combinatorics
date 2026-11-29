"""Exact four-linear-forest search. Write a replayable witness per graph."""
import argparse
from collections import Counter
from itertools import combinations, zip_longest
import gzip
import json
from pathlib import Path
import networkx as nx
from pysat.solvers import Solver


def verify(n, edges, colors):
    if len(edges) != len(colors) or len(set(map(tuple, edges))) != len(edges):
        raise ValueError("invalid edge list")
    if any(not 0 <= a < b < n for a, b in edges) or any(c not in range(4) for c in colors):
        raise ValueError("invalid edge or color")
    layers = [nx.empty_graph(n) for _ in range(4)]
    for (a, b), c in zip(edges, colors):
        layers[c].add_edge(a, b)
    for layer in layers:
        if max(dict(layer.degree()).values()) > 2 or not nx.is_forest(layer):
            raise ValueError("invalid linear forest")
    for v in range(n):
        ds = [layer.degree(v) for layer in layers]
        if sum(ds) == 7 and sorted(ds) != [1, 2, 2, 2]:
            raise ValueError("endpoint defect")
    if any(sum(d == 1 for _, d in layer.degree()) % 2 for layer in layers):
        raise ValueError("odd endpoint count")


def solve(graph):
    n = len(graph)
    edges = sorted(tuple(sorted(e)) for e in graph.edges())
    ids = {e: i for i, e in enumerate(edges)}
    def var(i, c):
        return 4 * i + c + 1
    cuts = 0
    with Solver(name="cadical195") as sat:
        for i in range(len(edges)):
            vs = [var(i, c) for c in range(4)]
            sat.add_clause(vs)
            for a, b in combinations(vs, 2):
                sat.add_clause([-a, -b])
        for v in graph:
            inc = [ids[tuple(sorted((v, u)))] for u in graph[v]]
            for c in range(4):
                for triple in combinations(inc, 3):
                    sat.add_clause([-var(i, c) for i in triple])
                if len(inc) == 7:
                    sat.add_clause([var(i, c) for i in inc])
        while sat.solve():
            model = set(sat.get_model())
            colors = [next(c for c in range(4) if var(i, c) in model) for i in range(len(edges))]
            before = cuts
            for c in range(4):
                layer = nx.Graph(e for e, color in zip(edges, colors) if color == c)
                for cycle in nx.cycle_basis(layer):
                    pairs = zip(cycle, cycle[1:] + cycle[:1])
                    sat.add_clause([-var(ids[tuple(sorted(e))], c) for e in pairs])
                    cuts += 1
            if before == cuts:
                verify(n, edges, colors)
                return dict(n=n, edges=edges, colors=colors, cycle_cuts=cuts)
    raise RuntimeError(f"UNSAT candidate requires independent proof: {edges}")


def cases():
    yield "K8", nx.complete_graph(8)
    # At order ten the complement is a disjoint union of cycles, of length >= 3.
    for sizes in [(10,), (7, 3), (6, 4), (5, 5), (4, 3, 3)]:
        comp = nx.disjoint_union_all(nx.cycle_graph(s) for s in sizes)
        yield "complement-" + "-".join(map(str, sizes)), nx.complement(comp)
    for n in [12, 14, 16, 18, 20, 24, 32, 48]:
        for seed in range(20):
            g = nx.random_regular_graph(7, n, seed=seed)
            yield f"random-{n}-{seed}", g
            h = g.copy()
            h.remove_edges_from(sorted(g.edges())[:1 + seed % 5])
            yield f"deleted-{n}-{seed}", h
        for distances in combinations(range(1, n // 2), 3):
            if distances[0] != 1:
                continue
            yield f"circulant-{n}-{distances}", nx.circulant_graph(n, (*distances, n // 2))
    # Odd dense blocks. K9 minus a path of length two and three independent
    # edges has one degree-six port and eight degree-seven vertices.
    block = nx.complete_graph(9)
    block.remove_edges_from([(1, 0), (0, 2), (3, 4), (5, 6), (7, 8)])
    g = nx.disjoint_union(block, block)
    g.add_edge(0, 9)
    yield "bridge-18", g
    for n in [16, 18, 20, 24, 32]:
        for seed in range(8):
            left = nx.random_regular_graph(7, 8, seed=seed)
            right = nx.random_regular_graph(7, n-8, seed=seed)
            g = nx.disjoint_union(left, right)
            a,b = sorted(left.edges())[seed]
            u,v = sorted(right.edges())[seed]
            g.remove_edges_from([(a,b),(8+u,8+v)])
            g.add_edges_from([(a,8+u),(b,8+v)])
            yield f"cut2-{n}-{seed}", g
    # Bipartite Cayley graph of F9 x F9. Use seven shifts (s, s^2).
    # Write F9 = F3[t]/(t^2+1) with elements encoded as a + 3*b.
    def add(x, y):
        return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)
    def square(x):
        a, b = x % 3, x // 3
        return (a*a - b*b) % 3 + 3 * ((2*a*b) % 3)
    h = nx.Graph()
    shifts = [[] for _ in range(7)]
    for x in range(9):
        for y in range(9):
            for s in range(7):
                edge = (9*x+y, 81+9*add(x,s)+add(y,square(s)))
                h.add_edge(*edge)
                shifts[s].append(edge)
    if set(dict(h.degree()).values()) != {7} or nx.girth(h) != 6:
        raise ValueError("incorrect Cayley graph")
    for first, second in combinations(shifts, 2):
        two_matchings = nx.Graph(first + second)
        sizes = list(map(len, nx.connected_components(two_matchings)))
        if set(dict(two_matchings.degree()).values()) != {2} or sizes != [6] * 27:
            raise ValueError("incorrect two-color cycles")
    yield "ternary-girth6", h
    # Replace each vertex by K2, and each cubic edge by K2,2.
    for label, base in [('petersen', nx.petersen_graph()), ('cube', nx.cubical_graph()),
                        ('dodecahedron', nx.dodecahedral_graph())]:
        yield "blowup-"+label, nx.convert_node_labels_to_integers(
            nx.lexicographic_product(base, nx.complete_graph(2)))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--verify", action="store_true")
    p.add_argument("--complements", type=Path, help="enumerate complements of graph6 inputs")
    args = p.parse_args()
    counts = Counter()
    graphs = cases() if args.complements is None else (
        (f"complement-g6-{i}", nx.complement(nx.from_graph6_bytes(row)))
        for i, row in enumerate(args.complements.read_bytes().splitlines()))
    opener = gzip.open if args.output.suffix == ".gz" else open
    if args.verify:
        with opener(args.output, "rt") as f:
            for case, row in zip_longest(graphs, f):
                if case is None or row is None:
                    raise ValueError("witness count mismatch")
                name, graph = case
                r = json.loads(row)
                edges = sorted(tuple(sorted(e)) for e in graph.edges())
                if name != r["name"] or len(graph) != r["n"] or edges != list(map(tuple, r["edges"])):
                    raise ValueError(f"witness graph mismatch: {name}")
                verify(r["n"], r["edges"], r["colors"])
                counts[r["n"]] += 1
    else:
        with opener(args.output, "wt") as f:
            for name, graph in graphs:
                r = solve(graph)
                print(json.dumps(dict(name=name, **r), separators=(",", ":")), file=f)
                counts[r["n"]] += 1
    print(dict(sorted(counts.items())))
