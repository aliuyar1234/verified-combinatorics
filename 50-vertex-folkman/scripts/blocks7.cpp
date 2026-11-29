// Three independently labelled cyclic blocks of seven, and one additional vertex.
#include "add_vertex.hpp"
int rotate7(int x, int d) { return ((x << d) | (x >> (7 - d))) & 127; }
bool avoids34(const Graph &g, int v, Mask red, Mask blue) {
    if (v == 21)
        return true;
    if (!g.clique(g.a[v] & red, 2) && avoids34(g, v + 1, red | (1u << v), blue))
        return true;
    return !g.clique(g.a[v] & blue, 3) && avoids34(g, v + 1, red, blue | (1u << v));
}
int main(int argc, char **argv) {
    if (argc == 2) {
        Graph core{22};
        std::ifstream rows(argv[1]);
        for (int v = 0; v < core.n; v++) {
            if (!(rows >> core.a[v]))
                return 2;
            core.a[v] &= (1u << core.n) - 1;
        }
        return AddVertex(core).solve() ? 0 : 1;
    }
    if (argc != 3)
        return 2;
    int offset = std::atoi(argv[1]), step = std::atoi(argv[2]);
    if (offset < 0 || step <= offset)
        return 2;
    std::vector<int> reps;
    for (int x = 0; x < 128; x++) {
        bool first = true;
        for (int r = 1; r < 7; r++)
            if (rotate7(x, r) < x)
                first = false;
        if (first)
            reps.push_back(x);
    }
    unsigned cores = 0, free = 0, eligible = 0;
    for (int a = offset; a < 8; a += step)
        for (int b = a; b < 8; b++)
            for (int c = b; c < 8; c++) {
                Graph base{21};
                for (int block = 0; block < 3; block++) {
                    int s = std::array{a, b, c}[block];
                    for (int i = 0; i < 7; i++)
                        for (int d = 1; d <= 3; d++)
                            if (s >> (d - 1) & 1)
                                base.toggle(7 * block + i, 7 * block + (i + d) % 7);
                }
                for (int ab : reps)
                    for (int ac : reps)
                        for (int bc = 0; bc < 128; bc++) {
                            Graph g = base;
                            for (int i = 0; i < 7; i++) {
                                g.a[i] |= (rotate7(ab, i) << 7) | (rotate7(ac, i) << 14);
                                g.a[7 + i] |= rotate7(bc, i) << 14;
                                for (int j = 0; j < 7; j++) {
                                    if (g.a[i] >> (7 + j) & 1)
                                        g.a[7 + j] |= 1u << i;
                                    if (g.a[i] >> (14 + j) & 1)
                                        g.a[14 + j] |= 1u << i;
                                    if (g.a[7 + i] >> (14 + j) & 1)
                                        g.a[14 + j] |= 1u << (7 + i);
                                }
                            }
                            cores++;
                            if (g.clique((1u << 21) - 1, 5))
                                continue;
                            free++;
                            if (avoids34(g, 0, 0, 0))
                                continue;
                            eligible++;
                            if (AddVertex(g).solve())
                                return 0;
                        }
            }
    std::cout << "offset " << offset << " cores " << cores << " K5-free " << free << " arrow34 "
              << eligible << " unrestricted extensions with arrow44 0" << std::endl;
}
