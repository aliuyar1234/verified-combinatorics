// Enumerate bad four-color families of size four or three, up to relabeling.
// Each side of the three-color prefix is a partition by incident color set.
// After fixing edge order on the left, independently permute right slots.
#include "support_iso.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U = uint64_t;
#ifndef SUPPORT_SIZE
#define SUPPORT_SIZE 4
#endif
constexpr int M = SUPPORT_SIZE;
static_assert(M == 3 || M == 4);
using Row = array<int, M>;
using Side = array<Row, 3>;
using Pair = pair<int, int>;
using Quad = array<array<Pair, M>, 4>;
vector<Row> perms;
struct Profile {
  Side v;
  int n;
};
vector<Profile> types;
struct Prepared {
  int n;
  U valid;
  array<U, 13> free;
};
Prepared prep(Profile const &p) {
  Prepared f{p.n, 0, {}};
  for (int a = 0; a < M; ++a)
    for (int b = 0; b < M; ++b)
      for (int c = 0; c < M; ++c) {
        int x = p.v[0][a], y = p.v[1][b], z = p.v[2][c];
        if (x == y || x == z || y == z)
          continue;
        U t = U(1) << (M * M * a + M * b + c);
        f.valid |= t;
        for (int j = 0; j <= p.n; ++j)
          if (x != j && y != j && z != j)
            f.free[j] |= t;
      }
  return f;
}
SupportOrbits<4, M> orbits;
void record(Quad const &q) {
  // Independent direct check of each obstruction before quotienting.
  for (auto [a, x] : q[0])
    for (auto [b, y] : q[1])
      if (a != b && x != y)
        for (auto [c, z] : q[2])
          if (c != a && c != b && z != x && z != y)
            for (auto [d, w] : q[3])
              assert(d == a || d == b || d == c || w == x || w == y || w == z);
  if (!orbits.insert(q))
    return;
  cout << "orbit " << orbits.size() << ":";
  for (auto &row : q) {
    cout << " [";
    for (auto [u, v] : row)
      cout << u << "," << v << " ";
    cout << "]";
  }
  cout << endl;
}
long long bad = 0, checked = 0;
void extend(Quad &q, vector<Pair> const &allowed, int start, int pos, int lm,
            int rm, int nL, int nR) {
  if (pos == M) {
    ++bad;
    record(q);
    return;
  }
  for (int i = start; i < int(allowed.size()); ++i) {
    auto [u, v] = allowed[i];
    // A new endpoint is distinct from every old endpoint and every
    // other choice in this color. Both-new pairs can occur repeatedly.
    int l = u == nL ? nL + pos : u, r = v == nR ? nR + pos : v;
    if ((lm >> l & 1) || (rm >> r & 1))
      continue;
    q[3][pos] = {l, r};
    extend(q, allowed, i + (u != nL || v != nR), pos + 1, lm | (1 << l),
           rm | (1 << r), nL, nR);
  }
}
int main() {
  Row p{};
  iota(p.begin(), p.end(), 0);
  do {
    perms.push_back(p);
  } while (next_permutation(p.begin(), p.end()));
  for (int t = 0; t <= M; t++)
    for (int ab = 0; ab <= M - t; ab++)
      for (int ac = 0; ac <= M - t; ac++)
        for (int bc = 0; bc <= M - t; bc++) {
          int mult[] = {
              0, M - t - ab - ac, M - t - ab - bc, ab, M - t - ac - bc, ac, bc,
              t};
          if (*min_element(mult, mult + 8) < 0)
            continue;
          Profile f{};
          array<int, 3> used{};
          for (int mask = 1; mask < 8; mask++)
            for (int k = 0; k < mult[mask]; k++, f.n++)
              for (int c = 0; c < 3; c++)
                if (mask & (1 << c))
                  f.v[c][used[c]++] = f.n;
          types.push_back(f);
        }
  if constexpr (M == 4)
    assert(types.size() == 81);
  vector<Prepared> left;
  for (auto const &f : types)
    left.push_back(prep(f));
  // Deduplicate within each right vertex profile by relabeling vertices.
  for (auto const &tr : types) {
    set<Side> seen;
    for (auto const &a : perms)
      for (auto const &b : perms)
        for (auto const &c : perms) {
          Profile sr = tr;
          Row const *order[] = {&a, &b, &c};
          int named = 0;
          array<int, 12> names{};
          for (int color = 0; color < 3; color++)
            for (int k = 0; k < M; k++) {
              int x = tr.v[color][(*order[color])[k]];
              if (!names[x])
                names[x] = ++named;
              sr.v[color][k] = names[x] - 1;
            }
          if (!seen.insert(sr.v).second)
            continue;
          auto r = prep(sr);
          for (size_t s = 0; s < types.size(); s++) {
            auto const &l = left[s];
            ++checked;
            if constexpr (M == 4)
              assert((l.valid & r.valid) !=
                     0); // Three size-four colors always have a rainbow.
            vector<Pair> allowed;
            int activeRows = 0, activeCols = 0;
            for (int i = 0; i <= l.n; i++) {
              for (int j = 0; j <= r.n; j++)
                if (!(l.free[i] & r.free[j])) {
                  if constexpr (M == 4)
                    assert(i != l.n || j != r.n);
                  allowed.emplace_back(i, j);
                  activeRows |= i == l.n ? 0xffff : 1 << i;
                  activeCols |= j == r.n ? 0xffff : 1 << j;
                }
            }
            if (popcount(unsigned(activeRows)) < M ||
                popcount(unsigned(activeCols)) < M)
              continue;
            Quad q{};
            for (int c = 0; c < 3; c++)
              for (int k = 0; k < M; k++)
                q[c][k] = {types[s].v[c][k], sr.v[c][k]};
            extend(q, allowed, 0, 0, 0, 0, l.n, r.n);
          }
        }
  }
  cout << "prefixes " << checked << " bad extensions " << bad << " orbits "
       << orbits.size() << endl;
}
