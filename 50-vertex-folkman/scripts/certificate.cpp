// Find short monochromatic-pair lemmas, then emit a preorder refutation.
// A slot is a vertex, or n + 3*hyperedge-index + color at a conflict.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>
using M = uint64_t;
int n, k;
M third[64][64]{}, near[64]{}, a[64]{}, extra[64]{}, all;
std::vector<M> edges;
std::vector<int> tokens;
int budget;
M bit(int i) { return M{1} << i; }
struct State {
    M un, used[3], ban[3];
};
State put(State s, int v, int c) {
    if (n == 23) {
        for (M x = s.used[c] & a[v]; x; x &= x - 1) {
            M common = a[v] & a[std::countr_zero(x)];
            for (M y = (x & (x - 1)) & common; y; y &= y - 1)
                s.ban[c] |= common & a[std::countr_zero(y)];
        }
    } else {
        for (M x = s.used[c] & near[v]; x; x &= x - 1)
            s.ban[c] |= third[v][std::countr_zero(x)];
    }
    s.ban[c] |= extra[v];
    s.used[c] |= bit(v);
    s.un &= ~bit(v);
    return s;
}
bool dfs(State s, bool emit) {
    if (--budget < 0)
        return false;
    if (!s.un)
        return false;
    int best = -1, bscore = -1;
    for (M x = s.un; x; x &= x - 1) {
        int v = std::countr_zero(x), d = 0, prod = 1;
        for (int c = 0; c < k; c++)
            if (!(s.ban[c] & bit(v))) {
                d++;
                prod *= 2 + std::popcount(put(s, v, c).ban[c] & ~s.ban[c] & s.un);
            }
        if (!d) {
            best = v;
            break;
        }
        int score = (d == 1 ? 100000 : d == 2 ? 10000 : 0) + prod;
        if (score > bscore) {
            bscore = score;
            best = v;
        }
    }
    if (emit)
        tokens.push_back(best);
    for (int c = 0; c < k; c++) {
        if (s.ban[c] & bit(best)) {
            if (!emit)
                continue;
            M cl = s.used[c] | bit(best);
            auto it = std::find_if(edges.begin(), edges.end(),
                                   [cl](M mask) { return (mask & cl) == mask; });
            if (it == edges.end())
                std::abort();
            tokens.push_back(n + 3 * int(it - edges.begin()) + c);
        } else if (!dfs(put(s, best, c), emit))
            return false;
    }
    return true;
}
void emit(State s, int u, int v, int w) {
    tokens.clear();
    budget = 10000000;
    if (!dfs(s, true))
        std::abort();
    std::cout << u << " " << v << " " << w << " " << tokens.size() << "\n";
    for (int op : tokens)
        std::cout << op << " ";
    std::cout << "\n" << std::flush;
}
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    std::ifstream f(argv[1]);
    M row;
    while (f >> row) {
        if (n >= 63)
            return 2;
        a[n++] = row;
    }
    if (n != 14 && n != 23 && n != 51 && n != 61)
        return 2;
    for (int i = 0; i < n; i++) {
        if (a[i] >= bit(n) || (a[i] & bit(i)))
            return 2;
        for (int j = 0; j < i; j++)
            if (bool(a[i] & bit(j)) != bool(a[j] & bit(i)))
                return 2;
    }
    k = n >= 51 ? 3 : 2;
    all = bit(n) - 1;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            for (int l = j + 1; l < n; l++)
                if ((a[i] & bit(j)) && (a[i] & a[j] & bit(l))) {
                    M t = bit(i) | bit(j) | bit(l);
                    if (n != 23)
                        edges.push_back(t);
                    else
                        for (int q = l + 1; q < n; q++)
                            if (a[i] & a[j] & a[l] & bit(q))
                                edges.push_back(t | bit(q));
                }
    for (int v = 0; v < n; v++) {
        near[v] = a[v];
        for (int w = 0; w < n; w++)
            if (a[v] & bit(w))
                third[v][w] = a[v] & a[w];
    }
    State root{all, {}, {}};
    int added = 0;
    int period = n == 61 ? 61 : 17;
    if (n == 23) {
        emit(root, -1, -1, -1);
        return 0;
    }
    for (;;) {
        budget = 1500;
        if (dfs(root, false)) {
            emit(root, -1, -1, -1);
            break;
        }
        int bu = -1, bv = -1, bw = -1;
        if (n == 61 && added < 4) {
            std::vector<std::array<int, 4>> seeds;
            for (int v = 1; v < n; v++)
                for (int w = v + 1; w < n; w++) {
                    auto p = put(put(root, 0, 0), v, 0);
                    if ((p.ban[0] & (bit(w) | bit(v))) || (extra[0] & bit(v)))
                        continue;
                    auto t = put(p, w, 0);
                    seeds.push_back({-std::popcount(t.ban[0]), 0, v, w});
                }
            std::sort(seeds.begin(), seeds.end());
            int best = 200000;
            for (size_t j = 0; j < std::min<size_t>(seeds.size(), 24); j++) {
                auto [rank, u, v, w] = seeds[j];
                budget = best;
                if (dfs(put(put(put(root, u, 0), v, 0), w, 0), false)) {
                    best -= budget;
                    bu = u;
                    bv = v;
                    bw = w;
                }
            }
        }
        for (int limit = 16; bu < 0; limit *= 2) {
            if (limit > 4000000)
                std::abort();
            int best = limit;
            for (int u = 0; u < n; u += period)
                for (int v = u + 1; v < n; v++) {
                    if (extra[u] & bit(v))
                        continue;
                    State pair = put(put(root, u, 0), v, 0);
                    budget = best;
                    if (dfs(pair, false)) {
                        best -= budget;
                        bu = u;
                        bv = v;
                        bw = v;
                        continue;
                    }
                    if (added >= 9 || best > 16384 || bu >= 0)
                        continue;
                    for (int w = v + 1; w < n; w++) {
                        if (pair.ban[0] & bit(w))
                            continue;
                        budget = std::max(1, best / 4);
                        int before = budget;
                        if (dfs(put(pair, w, 0), false)) {
                            best = 4 * (before - budget);
                            bu = u;
                            bv = v;
                            bw = w;
                        }
                    }
                }
        }
        State seed = put(put(root, bu, 0), bv, 0);
        if (bw != bv)
            seed = put(seed, bw, 0);
        emit(seed, bu, bv, bw);
        for (int r = 0; r < period; r++) {
            int u = bu / period * period + (bu + r) % period,
                v = bv / period * period + (bv + r) % period,
                w = bw / period * period + (bw + r) % period;
            if (w == v) {
                extra[u] |= bit(v);
                extra[v] |= bit(u);
            } else {
                for (auto [x, y, z] : {std::array<int, 3>{u, v, w}, {v, w, u}, {w, u, v}}) {
                    near[x] |= bit(y);
                    near[y] |= bit(x);
                    third[x][y] |= bit(z);
                    third[y][x] |= bit(z);
                }
            }
            edges.push_back(bit(u) | bit(v) | bit(w));
        }
        std::cerr << "lemma " << ++added << " pair " << bu << "," << bv << " proof tokens "
                  << tokens.size() << "\n";
    }
}
