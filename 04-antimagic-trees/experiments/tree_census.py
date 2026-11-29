"""Generate free tree representatives by leaf addition and canonical center encoding."""

COUNTS = [0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301,
          3159, 7741, 19320, 48629]

def rooted_code(graph, v, parent):
    codes = sorted(rooted_code(graph, w, v) for w in graph[v] if w != parent)
    return '(' + ''.join(codes) + ')'

def free_code(graph):
    degree = [len(ns) for ns in graph]
    leaves = [v for v, d in enumerate(degree) if d <= 1]
    left = len(graph)
    while left > 2:
        left -= len(leaves)
        new_leaves = []
        for v in leaves:
            for w in graph[v]:
                degree[w] -= 1
                if degree[w] == 1:
                    new_leaves.append(w)
        leaves = new_leaves
    if len(leaves) == 1:
        return rooted_code(graph, leaves[0], -1)
    a, b = leaves
    return '|'.join(sorted((rooted_code(graph, a, b), rooted_code(graph, b, a))))

def tree_orders(limit):
    trees = {free_code(((),)): ((),)}
    for n in range(1, limit + 1):
        assert len(trees) == COUNTS[n], (n, len(trees))
        yield n, trees.values()
        if n == limit:
            break
        next_trees = {}
        for graph in trees.values():
            for v in range(n):
                augmented = graph[:v] + (graph[v] + (n,),) + graph[v+1:] + ((v,),)
                next_trees.setdefault(free_code(augmented), augmented)
        trees = next_trees

def orient(graph, root):
    order, parent = [root], {root: None}
    children = [[] for _ in graph]
    for v in order:
        for w in graph[v]:
            if w != parent[v]:
                parent[w] = v
                children[v].append(w)
                order.append(w)
    return parent, children

def edge(a, b):
    return (a, b) if a < b else (b, a)

def verify(graph, labels, modulus=None):
    edges = {edge(i, j) for i, ns in enumerate(graph) for j in ns}
    assert labels.keys() == edges
    assert sorted(labels.values()) == list(range(1, len(graph)))
    sums = [sum(labels[edge(v, w)] for w in ns) for v, ns in enumerate(graph)]
    assert len(set(s % modulus if modulus else s for s in sums)) == len(graph)
    return sums
