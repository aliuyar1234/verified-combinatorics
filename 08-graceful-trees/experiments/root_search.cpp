// Descending-weight search for the free-tree census (at most 16 vertices).
#include <algorithm>
#include <cstdlib>

namespace {
struct Search {
    int q;
    const int *edges;
    int *labels;
    int budget;
    int visits = 0;

    int solve(int weight, unsigned pending, unsigned used) {
        if (weight == 0) return 1;
        if (budget >= 0 && ++visits > budget) return -1;
        unsigned candidates = pending;
        unsigned fixed = 0;
        for (int i = 0; i < q; ++i) {
            if (!(pending & (1u << i))) continue;
            int a = labels[edges[2 * i]], b = labels[edges[2 * i + 1]];
            if (a < 0 || b < 0) continue;
            int w = std::abs(a - b);
            if (w > weight || (fixed & (1u << w))) return 0;
            fixed |= 1u << w;
            if (w == weight) candidates = 1u << i;
        }
        for (int i = 0; i < q; ++i) {
            if (!(candidates & (1u << i))) continue;
            for (int orientation = 0; orientation < 2; ++orientation) {
                int a = edges[2 * i + orientation];
                int b = edges[2 * i + 1 - orientation];
                int oldA = labels[a], oldB = labels[b];
                int first = oldA >= 0 ? oldA : oldB >= 0 ? oldB - weight : 0;
                int last = (oldA >= 0 || oldB >= 0) ? first : q - weight;
                for (int x = first; x <= last; ++x) {
                    int y = x + weight;
                    if (x < 0 || y > q || (oldB >= 0 && oldB != y)) continue;
                    if ((oldA < 0 && (used & (1u << x))) ||
                        (oldB < 0 && (used & (1u << y)))) continue;
                    labels[a] = x;
                    labels[b] = y;
                    int result = solve(weight - 1, pending ^ (1u << i),
                                       used | (1u << x) | (1u << y));
                    if (result != 0) return result;
                    labels[a] = oldA;
                    labels[b] = oldB;
                }
            }
        }
        return 0;
    }
};
}

extern "C" int solve_rooted(int q, const int *edges, int root, int budget, int *labels) {
    if (q < 0 || q > 15 || root < 0 || root > 15) return -2;
    for (int i = 0; i < 2 * q; ++i) {
        if (edges[i] < 0 || edges[i] > 15) return -2;
    }
    std::fill(labels, labels + 16, -1);
    labels[root] = 0;
    Search search{q, edges, labels, budget};
    return search.solve(q, (1u << q) - 1, 1);
}
