// Reoptimize one vertex of a 22-vertex graph by exact enumeration of its neighborhoods.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using M = uint32_t;
using Graph = std::array<M, 22>;
constexpr M all = (1u << 21) - 1;
struct Extension {
    std::vector<uint8_t> clique = std::vector<uint8_t>(all + 1);
    std::vector<M> colorings;
    std::mt19937 rng;
    explicit Extension(unsigned seed) : rng(seed) {}
    std::pair<Graph, int> move(Graph g, int last, bool perturb) {
        // Relabel the vertex being replaced to index 21.
        auto swapBits = [last](M m) {
            return ((m >> last ^ m >> 21) & 1) ? m ^ ((1u << last) | (1u << 21)) : m;
        };
        std::swap(g[last], g[21]);
        for (M &m : g)
            m = swapBits(m);
        for (M s = 1; s <= all; s++) {
            int u = std::countr_zero(s);
            M rem = s & (s - 1);
            clique[s] = std::max<int>(clique[rem], 1 + clique[rem & g[u]]);
        }
        colorings.clear();
        // Color swapping gives one representative with bit zero set.
        for (M s = 1; s <= all; s += 2)
            if (clique[s] < 4 && clique[all ^ s] < 4)
                colorings.push_back(s);
        std::shuffle(colorings.begin(), colorings.end(), rng);
        int best = 2 * colorings.size() + 1;
        M selected = g[21] & all;
        unsigned ties = 0;
        for (M s = 1; s <= all; s++) {
            if (clique[s] >= 4)
                continue;
            bool maximal = true;
            for (M t = all ^ s; t; t &= t - 1)
                if (clique[s | (t & -t)] < 4) {
                    maximal = false;
                    break;
                }
            if (!maximal)
                continue;
            if (perturb && rng() % 8)
                continue;
            int value = 0;
            for (M c : colorings) {
                value += (clique[s & c] < 3) + (clique[s & ~c] < 3);
                if (value > best)
                    break;
            }
            if (value < best) {
                best = value;
                selected = s;
                ties = 1;
            } else if (value == best && rng() % ++ties == 0)
                selected = s;
        }
        for (int i = 0; i < 21; i++)
            g[i] = (g[i] & all) | ((selected >> i & 1) << 21);
        g[21] = selected;
        return {g, best};
    }
};
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    Extension engine(std::stoul(argv[1]));
    int rounds = std::stoi(argv[2]);
    Graph seed{};
    std::ifstream in(argv[3]);
    for (M &row : seed)
        if (!(in >> row))
            return 2;
    Graph g = seed, elite = seed;
    int best = 1 << 22;
    for (int i = 0; i < rounds; i++) {
        if (i % 40 == 0)
            g = (engine.rng() % 3) ? elite : seed;
        auto [next, s] = engine.move(g, engine.rng() % 22, i % 40 < 5);
        g = next;
        if (s < best) {
            best = s;
            elite = g;
            std::cout << "step " << i << " avoiding colorings up to swap " << s << std::endl;
            for (M row : g)
                std::cout << row << " ";
            std::cout << std::endl;
            if (!s)
                return 0;
        }
    }
    std::cout << "completed " << rounds << " neighborhood searches" << std::endl;
}
