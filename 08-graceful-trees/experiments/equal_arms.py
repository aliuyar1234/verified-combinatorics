"""Check the four-equal-arm formula at both attachment vertices."""
from pendant_census import check


def check_equal_arms(length, tail):
    labels = {0: 0}
    edges = []
    for j in range(length):
        for i in range(4):
            v = 4*j + i + 1
            labels[v] = ((i+1)*length - j//2 if j % 2 == 0
                         else (3-i)*length + j//2 + 1)
            edges.append((0 if j == 0 else v-4, v))
    check(labels, edges, 4*length+1)
    for root in [0, 4]:
        f = labels.copy() if root == 0 else {u: 4*length-x for u, x in labels.items()}
        assert f[root] == 0
        es = edges.copy()
        tip = root
        for _ in range(tail):
            q = len(f)
            f = {u: q-x for u, x in f.items()}
            f[q] = 0
            es.append((tip, q))
            tip = q
        check(f, es, len(f))


if __name__ == '__main__':
    for length in range(1, 65):
        for tail in range(17):
            check_equal_arms(length, tail)
    print('2176 verified placements (64 common lengths, 17 tail lengths, two attachment vertices)')
