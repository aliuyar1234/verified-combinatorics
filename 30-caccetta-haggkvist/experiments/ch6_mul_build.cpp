// Emit integer counts indexed by host, rooted product, flags and number
// of allowed test vertices. Each count multiplies (q-p)^a (-p)^(k-a).
#include "ch6_graph.hpp"
#include <cstdint>

struct Block {
    int id, r, k, s;
    std::vector<int> parents;
};
using Key = std::array<std::uint16_t, 5>;
using Counts = std::map<Key, int>;

std::map<std::pair<int, int>, std::vector<Block>> blocks;
void register_products(int r, int k, int s, int t, FILE *manifest, int &id) {
    Graph g = decode(t, r);
    std::vector<int> witnessed;
    for (int mask = 1; mask < (1 << r); ++mask) {
        for (int w = 0; w < r; ++w) {
            bool ok = true;
            for (int i = 0; i < r; ++i)
                if ((mask >> i & 1) && i != w && g[i][w] != 1)
                    ok = false;
            if (ok) {
                witnessed.push_back(mask);
                break;
            }
        }
    }
    std::vector<int> masks;
    auto visit = [&](auto &&self, int start) -> void {
        if (int(masks.size()) < k) {
            for (int j = start; j < int(witnessed.size()); ++j) {
                masks.push_back(witnessed[j]);
                self(self, j);
                masks.pop_back();
            }
            return;
        }
        for (const auto &perm : permutations[r]) {
            if (code(g, perm, r) != t)
                continue;
            std::vector<int> image;
            for (int m : masks) {
                int v = 0;
                for (int i = 0; i < r; ++i)
                    if (m >> i & 1)
                        v |= 1 << perm[i];
                image.push_back(v);
            }
            std::sort(image.begin(), image.end());
            if (image < masks)
                return;
        }
        blocks[{r, t}].push_back({id, r, k, s, masks});
        std::fprintf(manifest, "%d %d %d %d %d", id++, r, t, k, s);
        for (int m : masks)
            std::fprintf(manifest, " %d", m);
        std::fputc('\n', manifest);
    };
    visit(visit, 0);
}
int flag_code(const Graph &g, Order order, int r, int s, int offset) {
    if (!s)
        return 0;
    for (int i = 0; i < s; ++i)
        order[r + i] = order[offset + i];
    int a = code(g, order, r + s);
    if (s == 2) {
        std::swap(order[r], order[r + 1]);
        a = std::min(a, code(g, order, r + s));
    }
    return a;
}
int main(int argc, char **argv) {
    if (argc != 3) {
        std::fprintf(stderr, "usage: mul-build manifest counts\n");
        return 2;
    }
    FILE *manifest = std::fopen(argv[1], "w");
    FILE *out = std::fopen(argv[2], "wb");
    if (!manifest || !out)
        return 1;
    representatives[0] = {0};
    for (int n = 1; n <= 6; ++n)
        enumerate(n);
    int id = 0;
    for (int r = 1; r <= 4; ++r)
        for (int t : representatives[r])
            for (int s = 0; r + 2 * s < 6; ++s)
                register_products(r, 6 - r - 2 * s, s, t, manifest, id);
    if (std::fclose(manifest))
        return 1;
    for (int h = 0; h < int(representatives[6].size()); ++h) {
        Graph g = decode(representatives[6][h], 6);
        Counts counts;
        for (const auto &v : permutations[6])
            for (int r = 1; r <= 4; ++r) {
                auto it = blocks.find({r, code(g, v, r)});
                if (it == blocks.end())
                    continue;
                int outs[6]{}, ins[6]{};
                for (int z = r; z < 6; ++z)
                    for (int i = 0; i < r; ++i) {
                        if (g[v[i]][v[z]] == 1)
                            outs[z] |= 1 << i;
                        if (g[v[z]][v[i]] == 1)
                            ins[z] |= 1 << i;
                    }
                int left[3]{}, right[3]{};
                for (int s = 1; r + 2 * s < 6; ++s) {
                    left[s] = flag_code(g, v, r, s, 6 - 2 * s);
                    right[s] = flag_code(g, v, r, s, 6 - s);
                    if (left[s] > right[s])
                        std::swap(left[s], right[s]);
                }
                for (const auto &b : it->second) {
                    int a = 0;
                    bool inside = false;
                    for (int j = 0; j < b.k; ++j) {
                        int mask = b.parents[j];
                        if ((outs[r + j] & mask) == mask) {
                            inside = true;
                            break;
                        }
                        a += !(ins[r + j] & mask);
                    }
                    if (!inside)
                        counts[{(uint16_t)h, (uint16_t)b.id, (uint16_t)left[b.s],
                                (uint16_t)right[b.s], (uint16_t)a}]++;
                }
            }
        for (auto &[key, count] : counts) {
            uint16_t n = count;
            if (std::fwrite(key.data(), sizeof(n), 5, out) != 5 ||
                std::fwrite(&n, sizeof(n), 1, out) != 1)
                return 1;
        }
    }
    return std::fclose(out) != 0;
}
