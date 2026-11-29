// Exhaustive maximal inverse-closed connection sets on a cyclic group.
// With "dihedral", sample maximal connection sets on a dihedral group instead.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using M = __uint128_t;
using Rows = std::array<M, 65>;
int n;
bool dihedral, cover;
M red, green, active;
std::vector<Rows> orbit;
unsigned long long maximal = 0, avoiding = 0, witnesses = 0;
M bit(int v) { return M{1} << v; }
bool free4(const Rows &g) {
    // A clique translates to one containing the group identity.
    for (M x = g[0]; x; x &= x - 1) {
        int u = std::countr_zero(x);
        M common = (x & (x - 1)) & g[u];
        for (M y = common; y; y &= y - 1)
            if ((y & (y - 1)) & g[std::countr_zero(y)])
                return false;
    }
    return true;
}
Rows add(const Rows &g, int i) {
    Rows h = g;
    for (int v = 0; v < n; v++)
        h[v] |= orbit[i][v];
    return h;
}
struct Assignment {
    M un, used[3], ban[3];
};
bool color(const Rows &g, Assignment s) {
    if (!s.un) {
        if ((s.used[0] | s.used[1] | s.used[2]) != active)
            std::abort();
        for (M cls : s.used)
            for (M x = cls; x; x &= x - 1) {
                M neighbors = (x & (x - 1)) & g[std::countr_zero(x)];
                for (M y = neighbors; y; y &= y - 1)
                    if ((y & (y - 1)) & g[std::countr_zero(y)])
                        std::abort();
            }
        red = s.used[0];
        green = s.used[1];
        return true;
    }
    int best = -1, score = -1;
    for (M t = s.un; t; t &= t - 1) {
        int v = std::countr_zero(t), d = 0;
        for (int c = 0; c < 3; c++)
            d += !(s.ban[c] & bit(v));
        if (d == 0)
            return false;
        int weight = 100 * (3 - d) + std::popcount(g[v] & ~s.un);
        if (weight > score) {
            score = weight;
            best = v;
        }
    }
    for (int c = 0; c < 3; c++)
        if (!(s.ban[c] & bit(best))) {
            Assignment a = s;
            a.un ^= bit(best);
            for (M x = s.used[c] & g[best]; x; x &= x - 1)
                a.ban[c] |= g[best] & g[std::countr_zero(x)];
            a.used[c] |= bit(best);
            if (color(g, a))
                return true;
            if (!s.used[c])
                break;
        }
    return false;
}
void test(const Rows &g) {
    active = bit(n) - 1;
    maximal++;
    if (color(g, {bit(n) - 1, {}, {}})) {
        avoiding++;
        if (cover)
            std::cout << "C " << uint64_t(g[0]) << " " << uint64_t(red) << " " << uint64_t(green)
                      << "\n";
        return;
    }
    witnesses++;
    std::cout << "witness " << n;
    for (int v = 0; v < n; v++) {
        std::string digits;
        M row = g[v];
        do {
            digits.push_back(char('0' + row % 10));
            row /= 10;
        } while (row);
        std::reverse(digits.begin(), digits.end());
        std::cout << " " << digits;
    }
    std::cout << std::endl;
}
void enumerate(const Rows &g, int k, M skipped) {
    if (k == int(orbit.size())) {
        for (M t = skipped; t; t &= t - 1)
            if (free4(add(g, std::countr_zero(t))))
                return;
        test(g);
        return;
    }
    Rows h = add(g, k);
    if (free4(h)) {
        enumerate(h, k + 1, skipped);
        enumerate(g, k + 1, skipped | bit(k));
    } else
        enumerate(g, k + 1, skipped);
}
int main(int argc, char **argv) {
    if (argc < 2)
        return 2;
    n = std::atoi(argv[1]);
    if (argc == 5 && std::string(argv[2]) == "prune") {
        if (n < 4 || n > 63)
            return 2;
        M row = std::stoull(argv[3]);
        int rounds = std::atoi(argv[4]);
        Rows g{};
        if ((row & 1) || (row >> n))
            return 2;
        for (int i = 0; i < n; i++)
            g[i] = ((row << i) | (row >> (n - i))) & (bit(n) - 1);
        for (int i = 1; i < n; i++)
            if (bool(row & bit(i)) != bool(row & bit(n - i)))
                return 2;
        if (!free4(g))
            return 2;
        active = bit(n) - 1;
        if (color(g, {active, {}, {}}))
            return 1;
        active ^= bit(0);
        if (color(g, {active, {}, {}})) {
            std::cout << "every single deletion admits a coloring" << std::endl;
            return 0;
        }
        std::mt19937 rng(61);
        std::vector<int> vs(n);
        std::iota(vs.begin(), vs.end(), 0);
        for (int trial = 0; trial < rounds; trial++) {
            active = bit(n) - 1;
            std::shuffle(vs.begin(), vs.end(), rng);
            for (int v : vs) {
                active ^= bit(v);
                if (color(g, {active, {}, {}}))
                    active |= bit(v);
            }
            std::cout << "retained " << std::popcount(active) << " vertices, mask "
                      << uint64_t(active) << std::endl;
        }
        return 0;
    }
    cover = argc == 3 && std::string(argv[2]) == "--cover";
    dihedral = argc == 5 && std::string(argv[2]) == "dihedral";
    if ((argc != 2 && !cover && !dihedral) || (cover && n > 60))
        return 2;
    if (n < 4 || n > 65 || (dihedral && (n % 2 || argc != 5)))
        return 2;
    int m = dihedral ? n / 2 : n;
    auto mul = [m](int x, int y) {
        return (((x / m) ^ (y / m)) * m + (x % m + (x / m ? m - y % m : y % m)) % m);
    };
    M seen = 1;
    for (int u = 1; u < n; u++)
        if (!(seen & bit(u))) {
            int inv = 0;
            while (mul(u, inv) != 0)
                inv++;
            seen |= bit(u) | bit(inv);
            Rows r{};
            for (int v = 0; v < n; v++)
                r[v] = bit(mul(v, u)) | bit(mul(v, inv));
            orbit.push_back(r);
        }
    Rows g{};
    if (!dihedral)
        enumerate(g, 0, 0);
    else {
        int rounds = std::atoi(argv[3]);
        std::mt19937 rng(std::atoi(argv[4]));
        std::vector<int> order(orbit.size());
        std::iota(order.begin(), order.end(), 0);
        for (int t = 0; t < rounds; t++) {
            g = {};
            std::shuffle(order.begin(), order.end(), rng);
            for (int i : order) {
                Rows h = add(g, i);
                if (free4(h))
                    g = h;
            }
            test(g);
        }
    }
    std::cout << n << " maximal tested " << maximal << " colorable " << avoiding << " witnesses "
              << witnesses << std::endl;
}
