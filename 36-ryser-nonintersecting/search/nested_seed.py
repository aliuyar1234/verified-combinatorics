"""Additional equality-partition SAT constraints for the nested White obstruction."""

from itertools import combinations


def add_core(solver, n, eq, top, seed, cycle):
    def var():
        nonlocal top
        top += 1
        return top

    # Impose a shortest cover of the seed's last two columns. Only these
    # two columns can witness intersections among the seven projected rows.
    values = {(a, p) for a in range(7) for p in (2, 3)}
    T = next(
        T
        for k in (1, 2)
        for T in combinations(sorted(values), k)
        if all(any(row[p] == seed[a][p] for a, p in T) for row in seed)
    )
    for a in range(7, 11):
        for b, p in T:
            solver.add_clause([-eq(a, b, p)])
    for a, b in combinations(range(7, 11), 2):
        for p in (2, 3):
            solver.add_clause([-eq(a, b, p)])
    # The distinguished row b=7 has at most one trailing incidence with f.
    for i, j in combinations(range(7), 2):
        for p in (2, 3):
            for q in (2, 3):
                solver.add_clause([-eq(i, 7, p), -eq(j, 7, q)])
    # Name the two cover vertices by their incidence columns on the board.
    # Nonempty incidence follows from the six private witnesses below.
    S = []
    for _ in range(2):
        part = var()  # true means part 3
        uses = [var() for a in range(n)]
        for a, b in combinations(range(n), 2):
            for p, off in ((2, part), (3, -part)):
                e = eq(a, b, p)
                solver.add_clause([off, -uses[a], -uses[b], e])
                solver.add_clause([off, -uses[a], -e, uses[b]])
                solver.add_clause([off, -uses[b], -e, uses[a]])
        S.append(uses)

    features = [
        [eq(a, 7, p) if a != 7 else None for p in range(4)] + [s[a] for s in S]
        for a in range(n)
    ]
    for a, hits in enumerate(features):
        if a != 7:
            solver.add_clause(hits)
    for i in range(6):
        witnesses = []
        for a, hits in enumerate(features):
            if a == 7:
                continue
            w = var()
            witnesses.append(w)
            for j, h in enumerate(hits):
                solver.add_clause([-w, h if i == j else -h])
        solver.add_clause(witnesses)
    if cycle:
        # Each of the five positions may reuse a core row. Matching <=2
        # rules out chords; injectivity prevents folded walks.
        positions = [[var() for _ in range(n)] for _ in range(5)]
        for pos in positions:
            solver.add_clause(pos)
            for x, y in combinations(pos, 2):
                solver.add_clause([-x, -y])
        for pos, nxt in zip(positions, positions[1:] + positions[:1]):
            for a in range(n):
                for b in range(n):
                    if a != b:
                        for p in range(4):
                            solver.add_clause([-pos[a], -nxt[b], -eq(a, b, p)])
        for i, j in combinations(range(5), 2):
            for a in range(n):
                solver.add_clause([-positions[i][a], -positions[j][a]])
    return top
