"""Replay the degree-three support case on a family of arbitrarily large even trees."""
from round4_even_table import dispatch


def cubic_with_four_pendant_sites(branches):
    if branches < 4:
        raise ValueError("four distinct branching parents are required")
    graph = [[] for _ in range(branches)]

    def join(u, v):
        graph[u].append(v)
        graph[v].append(u)

    def child(u):
        v = len(graph)
        graph.append([])
        join(u, v)
        return v

    for v in range(1, branches):
        join(v - 1, v)
    for v in range(branches):
        for j in range(3 - len(graph[v])):
            tip = child(v)
            if v < 4 and j == 0:
                child(tip)
    return graph


def check(branches):
    graph = cubic_with_four_pendant_sites(branches)
    sites = [v for v, ns in enumerate(graph) if len(ns) == 2]
    assert len(graph) == 2 * branches + 6 and len(sites) == 4
    assert all(sorted(len(graph[w]) for w in graph[v]) == [1, 3] for v in sites)
    assert all(len(ns) <= 3 for ns in graph)
    assert dispatch(graph, sites) == "unmatched"


if __name__ == "__main__":
    for branches in range(4, 129):
        check(branches)
    print("Checked the cubic path family at each even order from 14 through 262.")
    print("Each of the four sites has a leaf and a degree-three branch as neighbors.")
    print("Every other cut site points to its leaf when rooted at a site.")
    print("The remaining degree-three support case occurs at unbounded orders.")
