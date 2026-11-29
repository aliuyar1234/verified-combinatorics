// Enumerate two cyclic blocks of equal order. Rotating the second block leaves
// its internal edges fixed and rotates the connecting difference set.
#include "graph445.hpp"
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    int m = std::atoi(argv[1]);
    if (m < 2 || m > 11)
        return 2;
    unsigned tested = 0, free = 0, hits = 0;
    for (int x = 0; x < (1 << m); x++) {
        bool canonical = true;
        for (int d = 1; d < m; d++)
            if (((x >> d) | ((x << (m - d)) & ((1 << m) - 1))) < x)
                canonical = false;
        if (!canonical)
            continue;
        for (int a = 0; a < (1 << (m / 2)); a++)
            for (int b = a; b < (1 << (m / 2)); b++) {
                // Swapping blocks also reflects cross differences. All cross
                // masks are scanned, so ordered internal masks suffice.
                Graph g{2 * m};
                for (int i = 0; i < m; i++) {
                    for (int j = i + 1; j < m; j++) {
                        int mask = 1 << (std::min(j - i, m + i - j) - 1);
                        if (a & mask)
                            g.toggle(i, j);
                        if (b & mask)
                            g.toggle(m + i, m + j);
                    }
                    for (int j = 0; j < m; j++)
                        if (x >> ((j - i + m) % m) & 1)
                            g.toggle(i, m + j);
                }
                tested++;
                if (g.clique((1u << g.n) - 1, 5))
                    continue;
                free++;
                if (!g.score(1)) {
                    hits++;
                    g.report();
                }
            }
    }
    std::cout << "order " << 2 * m << " templates " << tested << " K5-free " << free << " arrows "
              << hits << std::endl;
}
