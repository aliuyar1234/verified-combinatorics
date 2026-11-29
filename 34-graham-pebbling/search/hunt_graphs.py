from collections import deque

# Edge numbering follows get_lemke_graph in the authors' implementation.
EDGES = (
    (
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 5),
        (5, 6),
        (6, 7),
        (7, 1),
        (3, 6),
        (3, 8),
        (4, 7),
        (5, 7),
        (5, 8),
        (7, 8),
    ),
    (
        (1, 2),
        (1, 6),
        (2, 3),
        (2, 6),
        (3, 4),
        (3, 7),
        (4, 5),
        (4, 7),
        (4, 8),
        (5, 6),
        (6, 7),
        (6, 8),
    ),
    (
        (1, 2),
        (1, 6),
        (2, 3),
        (3, 4),
        (3, 7),
        (3, 5),
        (4, 5),
        (4, 7),
        (4, 8),
        (5, 6),
        (5, 8),
        (6, 7),
        (6, 8),
        (7, 8),
    ),
)


def product_graph(a, b):
    n = max(max(e) for e in a)
    m = max(max(e) for e in b)
    adj = [[] for _ in range(n * m)]

    def edge(x, y):
        adj[x].append(y)
        adj[y].append(x)

    for x, y in a:
        for j in range(m):
            edge((x - 1) * m + j, (y - 1) * m + j)
    for x, y in b:
        for i in range(n):
            edge(i * m + x - 1, i * m + y - 1)
    return adj


def distances(adj, r):
    ds = [-1] * len(adj)
    q = deque([r])
    ds[r] = 0
    while q:
        v = q.popleft()
        for u in adj[v]:
            if ds[u] < 0:
                ds[u] = ds[v] + 1
                q.append(u)
    return ds
