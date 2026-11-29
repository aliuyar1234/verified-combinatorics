// Scalar rows for unions of out-neighborhoods whose parents have a source.
#include "ch6_graph.hpp"

int main() {
    representatives[0] = {0};
    for (int n = 1; n <= 6; ++n)
        enumerate(n);
    std::map<std::pair<int, int>, std::pair<int, int>> labels;
    for (int t : representatives[5]) {
        Graph g = decode(t, 5);
        for (int m = 1; m < 32; ++m) {
            // Singletons reproduce the intersection row.
            if ((m & (m - 1)) == 0)
                continue;
            bool sourced = false;
            for (int i = 0; i < 5; ++i)
                if (m >> i & 1) {
                    bool ok = true;
                    for (int j = 0; j < 5; ++j)
                        if (i != j && (m >> j & 1) && g[i][j] != 1)
                            ok = false;
                    sourced |= ok;
                }
            if (!sourced)
                continue;
            for (auto &perm : permutations[5]) {
                int mask = 0;
                for (int i = 0; i < 5; ++i)
                    if (m >> perm[i] & 1)
                        mask |= 1 << i;
                labels.emplace(std::pair{code(g, perm, 5), mask}, std::pair{t, m});
            }
        }
    }
    for (int h : representatives[6]) {
        Graph g = decode(h, 6);
        std::map<std::pair<int, int>, std::pair<int, int>> rows;
        for (int z = 0; z < 6; ++z) {
            auto v = identity;
            std::swap(v[z], v[5]);
            int t = code(g, v, 5), out = 0, in = 0;
            for (int j = 0; j < 5; ++j) {
                if (g[v[j]][z] == 1)
                    out |= 1 << j;
                if (g[z][v[j]] == 1)
                    in |= 1 << j;
            }
            for (int m = 1; m < 32; ++m) {
                auto it = labels.find({t, m});
                if ((out & m) || it == labels.end())
                    continue;
                auto &[a, b] = rows[it->second];
                a += (m & in) != m;
                ++b;
            }
        }
        for (auto [key, value] : rows)
            std::printf("%d %d %d %d %d\n", h, key.first, key.second, value.first, value.second);
    }
    return std::ferror(stdout) != 0;
}
