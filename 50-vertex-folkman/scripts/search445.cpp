// clang++ -std=c++20 -O3 scripts/search445.cpp -o .work/search445
#include "graph445.hpp"
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    int n = std::atoi(argv[1]), rounds = std::atoi(argv[2]);
    if (n < 19 || n > 22 || rounds < 0)
        return 2;
    std::mt19937 rng(std::atoi(argv[3]));
    std::vector<Graph> seeds;
    for (int order : {n, 23}) {
        for (int s = 0; s < (1 << (order / 2)); s++) {
            Graph g{order};
            for (int i = 0; i < order; i++)
                for (int j = i + 1; j < order; j++)
                    if (s & (1 << (std::min(j - i, order + i - j) - 1)))
                        g.toggle(i, j);
            if (g.clique((1u << order) - 1, 5) || g.score(1))
                continue;
            g.report();
            if (order == 23) {
                g.n = n;
                seeds.push_back(g);
            }
        }
    }
    if (seeds.empty())
        return 1;
    std::vector<std::pair<int, int>> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.emplace_back(i, j);
    int best = 1000000;
    Graph g = seeds.front();
    int score = 0;
    for (int t = 0; t < rounds; t++) {
        if (t % 500 == 0) {
            g = seeds[rng() % seeds.size()];
            score = g.score(1000);
        }
        Graph h = g;
        int remove = 1 + rng() % 8;
        for (int k = 0; k < remove; k++) {
            auto [i, j] = pairs[rng() % pairs.size()];
            if (h.a[i] & (1u << j))
                h.toggle(i, j);
        }
        std::shuffle(pairs.begin(), pairs.end(), rng);
        for (auto [i, j] : pairs)
            if (!(h.a[i] & (1u << j)) && !h.clique(h.a[i] & h.a[j] & ((1u << n) - 1), 3))
                h.toggle(i, j);
        int val = h.score(std::min(1000, score + 16));
        if (val < best) {
            best = val;
            std::cout << "trial " << t << " avoiders " << val << " (capped)" << std::endl;
        }
        if (!val) {
            h.report();
            return 0;
        }
        if (val <= score || (val < score + 15 && rng() % 16 == 0) || rng() % 100 == 0) {
            g = h;
            score = h.score(1000);
        }
    }
    std::cout << "completed " << rounds << " trials at order " << n << std::endl;
}
