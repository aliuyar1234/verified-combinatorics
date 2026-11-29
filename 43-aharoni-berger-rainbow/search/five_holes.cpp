// Build: c++ -O3 -std=c++17 search/five_holes.cpp -o tmp/five_holes
// Run: tmp/five_holes
//
// Color c omits left and right vertex c from a 6-by-6 board. Its permutation
// fixes c as a placeholder. The edge (c,c) does not belong to the matching.
// Edges in different colors may coincide.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>

using Perm = std::array<int, 6>;
using Board = std::array<unsigned, 6>;

std::array<std::vector<Perm>, 5> permutations;
long long total = 0, first_eliminations = 0, second_eliminations = 0;

unsigned bit(int i) { return 1u << i; }

bool contains_permutation(const Board &board, int color) {
    for (const auto &row : permutations[color]) {
        bool fits = true;
        for (int i = 0; i < 6; ++i) {
            if (i != color && !(board[i] & bit(row[i]))) {
                fits = false;
                break;
            }
        }
        if (fits) return true;
    }
    return false;
}

bool has_obstruction(const Perm &a, const Perm &b, const Perm &c) {
    ++total;
    // good[X][Y] means a first-three rainbow avoids the two left endpoints
    // X and the two right endpoints Y.
    bool good[64][64] = {};
    for (int i = 0; i < 6; ++i) {
        if (i == 0) continue;
        for (int j = 0; j < 6; ++j) {
            if (j == 1 || j == i || b[j] == a[i]) continue;
            for (int k = 0; k < 6; ++k) {
                if (k == 2 || k == i || k == j || c[k] == a[i] || c[k] == b[j]) continue;
                unsigned left = 63 ^ bit(i) ^ bit(j) ^ bit(k);
                unsigned right = 63 ^ bit(a[i]) ^ bit(b[j]) ^ bit(c[k]);
                for (unsigned u = left; u; u &= u-1)
                    for (unsigned v = right; v; v &= v-1)
                        good[left ^ (u & -u)][right ^ (v & -v)] = true;
            }
        }
    }
    auto extends = [&](int i, int j, int k, int l) {
        return i != k && j != l && good[bit(i) | bit(k)][bit(j) | bit(l)];
    };
    // Discard each fourth-row edge for which every fifth permutation has
    // some edge completing a rainbow with it.
    Board live = {};
    for (int i = 0; i < 6; ++i) {
        if (i == 3) continue;
        for (int j = 0; j < 6; ++j) {
            if (j == 3) continue;
            Board bad = {};
            for (int k = 0; k < 6; ++k)
                for (int l = 0; l < 6; ++l)
                    if (k != 4 && l != 4 && !extends(i, j, k, l)) bad[k] |= bit(l);
            if (contains_permutation(bad, 4)) live[i] |= bit(j);
        }
    }
    if (!contains_permutation(live, 3)) {
        ++first_eliminations;
        return false;
    }
    // For a whole surviving fourth permutation, a bad fifth permutation must
    // avoid all its extendible neighbors simultaneously.
    for (const auto &row : permutations[3]) {
        bool fits = true;
        for (int i = 0; i < 6; ++i)
            if (i != 3 && !(live[i] & bit(row[i]))) fits = false;
        if (!fits) continue;
        Board bad = {};
        for (int k = 0; k < 6; ++k) {
            for (int l = 0; l < 6; ++l) {
                if (k == 4 || l == 4) continue;
                bool blocked = true;
                for (int i = 0; i < 6; ++i)
                    if (i != 3 && extends(i, row[i], k, l)) blocked = false;
                if (blocked) bad[k] |= bit(l);
            }
        }
        if (contains_permutation(bad, 4)) return true;
    }
    ++second_eliminations;
    return false;
}

int main() {
    for (int c = 0; c < 5; ++c) {
        Perm row;
        std::iota(row.begin(), row.end(), 0);
        do {
            if (row[c] == c) permutations[c].push_back(row);
        } while (std::next_permutation(row.begin(), row.end()));
    }
    for (const auto &a : permutations[0])
        for (const auto &b : permutations[1])
            for (const auto &c : permutations[2])
                if (has_obstruction(a, b, c)) {
                    std::fprintf(stderr, "Obstruction for three-row prefix %lld\n", total);
                    return EXIT_FAILURE;
                }
    std::printf("%lld prefixes checked, %lld first eliminations, %lld second eliminations\n",
                total, first_eliminations, second_eliminations);
    return EXIT_SUCCESS;
}
