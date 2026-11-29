"""Install the abstract Round 6 core on actual child blocks and verify each edge."""
from round6_abstract_profiles import capacity, find, profiles, realize
from round4_two_swaps_table import supply
from tree_census import edge, orient, verify


def model_tree(key, spare, pooled):
    """Use an owning root, then connect the marked groups through chain tails."""
    root_group = next(i for i, (_, width) in enumerate(key) if width >= 3)
    groups = (key[root_group],) + key[:root_group] + key[root_group+1:]
    graph = [[]]

    def child(v):
        w = len(graph)
        graph.append([v])
        graph[v].append(w)
        return w

    parent = 0
    for chains, width in groups:
        ends = []
        for length in chains:
            end = parent
            for _ in range(length):
                end = child(end)
            ends.append(end)
        for _ in range(width - len(chains)):
            child(parent)
        for end in ends[1:]:
            child(end)
        parent = child(ends[0])
    parity = sum(w for _, w in groups) % 2
    # Append regular vertices along one chain. A pair of spare blocks
    # adds an even number of children, preserving the prescribed order parity.
    extra = [3] if parity else []
    while len(graph) + sum(extra) < 57 or extra.count(spare) < 2:
        extra.extend([spare, spare])
    if pooled:
        extra = [sum(extra)]
    for width in extra:
        for _ in range(width - 1):
            child(parent)
        parent = child(parent)
    assert len(graph) >= 57 and len(graph) % 2 == 1
    return graph


def extract(graph, r):
    _, kids = orient(graph, r)
    sites = {v for v, ns in enumerate(graph) if len(ns) == 2}
    assert len(sites) == 4 and len(graph[r]) >= 3 and sites.intersection(graph[r])
    groups = []
    for v, ch in enumerate(kids):
        if v in sites:
            continue
        paths = []
        for w in ch:
            path = []
            while w in sites:
                path.append(w)
                (w,) = kids[w]
            if path:
                paths.append(tuple(path))
        if paths:
            paths.sort(key=lambda p: (len(p), p))
            lengths = tuple(map(len, paths))
            k, width = len(paths), len(ch)
            small = width if width < k+2 else k+2+(width-k-2)%2
            groups.append(((lengths, small), v, paths))
    groups.sort()
    key = tuple(g for g, _, _ in groups)
    order = []
    address = []
    residual = list(map(len, kids))
    for (_, small), v, paths in groups:
        address.append(v)
        residual[v] -= small
        for path in paths:
            address.extend(path)
            order.extend(path)
            for w in path:
                residual[w] -= 1
    assert set(order) == sites and len(order) == 4
    assert all(w >= 0 and w != 1 for w in residual)
    pairs = [v for v,w in enumerate(residual) for _ in range((w-3*(w%2))//2)]
    triples = [v for v,w in enumerate(residual) if w%2]
    if sum(w for _,w in key)%2:
        address.append(triples.pop())
    if len(pairs) >= 2:
        spare = 2
        address.extend(pairs[:2])
    else:
        assert len(triples) >= 2
        spare = 3
        address.extend(triples[:2])
    return kids, key, spare, address, order


def replay(graph, r):
    q = len(graph)
    kids, key, spare, address, sites = extract(graph, r)
    e, inc, partner, blocks = find(capacity(key, (spare, spare)))
    rows = [[] for _ in graph]
    for v, (owner, pins, labels) in zip(address, blocks, strict=True):
        if owner >= 0:
            assert sites[owner] == v
        assert all(sites[i] in kids[v] and inc[i] in labels for i in pins)
        rows[v].extend(labels)
    residual = [len(ch) - len(row) for ch,row in zip(kids,rows)]
    assert all(w >= 0 and w != 1 for w in residual)
    demand = sum(w%2 for w in residual)
    assert demand%2 == 0
    triples = supply(q, e, demand//2)
    assert triples is not None
    packets = []
    used = set(range(1, e+1))
    for a,b,c in triples:
        packet = (a, b, -c if a+b==c else c)
        packets.extend((packet, tuple(-x for x in packet)))
        used.update((a,b,c))
    pairs = [i for i in range(1,q//2+1) if i not in used]
    labels = {}
    for v, ch in enumerate(kids):
        row = rows[v]
        if residual[v]%2:
            row.extend(packets.pop())
        for _ in range((residual[v]-3*(residual[v]%2))//2):
            x = pairs.pop()
            row.extend((x,-x))
        for i,w in enumerate(sites):
            if w in ch:
                row.remove(inc[i])
                labels[edge(v,w)] = inc[i]%q
        for w,x in zip((w for w in ch if w not in sites),row,strict=True):
            labels[edge(v,w)] = x%q
    assert not pairs and not packets
    sums = verify(graph, labels, q)
    assert sums[r]%q == 0
    assert all(sums[v]%q == inc[partner[i]]%q for i,v in enumerate(sites))
    return key, spare


if __name__ == "__main__":
    count = 0
    for key in profiles():
        if max(w for _,w in key) < 3:
            continue
        for spare in (2,3):
            for pooled in (False,True):
                graph = model_tree(key, spare, pooled)
                actual, used = replay(graph, 0)
                assert actual == key and (pooled or used == spare)
                count += 1
    print("Complete edge bijections, residues, both swaps and branching-root zero:", count, "replays.")
    graph, _ = realize((((1,3),2),), ())
    site_parent = graph[0][0]
    key, spare = replay(graph, site_parent)
    assert len(graph) == 57 and key == (((1,3),3),)
    print("Order-57 tight (1,3) example: rerooting at its three-edge branch gives a complete labeling.")
