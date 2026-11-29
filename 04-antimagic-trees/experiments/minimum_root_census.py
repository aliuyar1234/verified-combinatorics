"""Follow the even-three proof's root and cut choices without searching for either."""
from collections import Counter
import json
from bonus_census import finish
from constructions import assemble, meng
from tree_census import orient, tree_orders


def label(graph):
    q = len(graph) - 1
    root = min((v for v in range(len(graph)) if len(graph[v]) >= 3),
               key=lambda v: (len(graph[v]), v))
    parent, children = orient(graph, root)
    depth = {root: 0}
    for v in parent:
        if v != root:
            depth[v] = depth[parent[v]] + 1
    sites = sorted((v for v in parent if len(graph[v]) == 2), key=lambda v: (depth[v], v))
    a, b, c = sites
    if parent[b] == a and parent[c] == b:
        z, = children[c]
        for x in range(1, q):
            result = finish(graph, assemble(graph, root, q, sites,
                                            {b: q, c: x, z: q-x}, {}, []))
            if result is not None:
                return 'chain'
        raise AssertionError((graph, root, 'chain'))
    if parent[b] == a:
        a, b, c = a, c, b
    method = 'nonadjacent'
    if q == 11 and parent[a] == parent[b] and len(children[parent[a]]) == 2:
        root = parent[a]
        parent, children = orient(graph, root)
        method = 'order-12 reroot'
    pa, pb = parent[a], parent[b]
    z, = children[c]
    assert len(graph[z]) != 2 and len(graph[root]) != len(graph[z])+1
    assert a not in graph[b]
    if pa == pb:
        if len(children[pa]) % 2 == 0:
            params = [(1,-1,-2,[1,-1],None,[])]
        else:
            params = meng.gadget_na_same(q,1,len(children[pa]))
    else:
        params = meng.gadget_na_distinct(q,len(children[pa])%2,len(children[pb])%2)
    for alpha,beta,delta,cp,cq,host in params:
        forced = {a:alpha,b:beta,children[a][0]:delta%q,children[b][0]:(-delta)%q,z:q}
        cores = {pa:cp} if pa == pb else {pa:cp,pb:cq}
        if finish(graph,assemble(graph,root,q,sites,forced,cores,host)) is not None:
            return method
    raise AssertionError((graph, root, a, b, c, method))


if __name__ == '__main__':
    for n, trees in tree_orders(16):
        if n % 2 or n < 4:
            continue
        methods = Counter(label(g) for g in trees if sum(len(ns) == 2 for ns in g) == 3)
        print(json.dumps(dict(order=n,verified=sum(methods.values()),methods=methods)),flush=True)
