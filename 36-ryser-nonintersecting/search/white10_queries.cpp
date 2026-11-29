// Necessary incidence test for a disjoint t-tuple avoiding a trailing query.
// See RESULTS.md for the counting argument. Inputs are ten projected seed rows.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

using Mask = unsigned;

bool hit(const std::vector<Mask> &supports, Mask query, int budget,
         const std::vector<Mask> &rows, bool preserveSeven) {
  // Select a smallest support still disjoint from the proposed query.
  for (Mask s : supports) {
    if (s & query)
      continue;
    if (!budget)
      return false;
    for (Mask bits = s; bits; bits &= bits - 1) {
      Mask next = query | (bits & -bits);
      if ((!preserveSeven || std::popcount(rows[next]) <= 3) &&
          hit(supports, next, budget - 1, rows, preserveSeven))
        return true;
    }
    return false;
  }
  return true;
}

struct Probe {
  int nx, ny;
  Mask left;
  std::vector<Mask> rows;

  explicit Probe(const std::array<std::pair<int, int>, 10> &edges)
      : nx(0), ny(0) {
    for (auto [x, y] : edges) {
      nx = std::max(nx, x + 1);
      ny = std::max(ny, y + 1);
    }
    left = (1u << nx) - 1;
    rows.resize(1u << (nx + ny));
    for (unsigned i = 0; i < edges.size(); ++i) {
      auto [x, y] = edges[i];
      rows[1u << x] |= 1u << i;
      rows[1u << (nx + y)] |= 1u << i;
    }
    for (Mask s = 1; s < rows.size(); ++s)
      rows[s] = rows[s & (s - 1)] | rows[s & -s];
  }

  std::vector<Mask> candidates(int t) const {
    // An outside t-tuple uses at most t seen vertices on either trailing side.
    // Outside its footprint and <=2t leading coincidences, the trailing graph
    // still has matching number <=3-t, hence a vertex cover of size <=3-t.
    std::vector<Mask> extra, result;
    for (Mask s = 0; s < rows.size(); ++s)
      if (std::popcount(s) <= 3 - t)
        extra.push_back(s);
    std::vector<bool> possible(rows.size());
    for (Mask s = 0; s < rows.size(); ++s) {
      if (std::popcount(s & left) > t || std::popcount(s & ~left) > t)
        continue;
      // Existence of an already feasible proper subset makes this one
      // redundant.
      bool redundant = false;
      for (Mask bits = s; bits; bits &= bits - 1)
        if (possible[s ^ (bits & -bits)]) {
          redundant = true;
          break;
        }
      possible[s] =
          redundant || std::any_of(extra.begin(), extra.end(), [&](Mask a) {
            return std::popcount(rows[s] | rows[a]) >= 10 - 2 * t;
          });
      if (possible[s] && !redundant)
        result.push_back(s);
    }
    std::sort(result.begin(), result.end(), [](auto a, auto b) {
      return std::popcount(a) < std::popcount(b);
    });
    return result;
  }
};

using WideMask = uint64_t;

// Every admissible single-row response has an old-coordinate support. A query
// closes this seed exactly when eight of its vertices hit every such support.
bool smallCover(const std::vector<WideMask> &supports, WideMask picked,
                int budget) {
  WideMask disjointFrom = 0, branch = 0;
  int lower = 0;
  for (WideMask s : supports) {
    if (s & picked)
      continue;
    if (!s)
      return false;
    if (!branch)
      branch = s;
    if (!(s & disjointFrom)) {
      if (++lower > budget)
        return false;
      disjointFrom |= s;
    }
  }
  if (!branch)
    return true;
  for (WideMask bits = branch; bits; bits &= bits - 1)
    if (smallCover(supports, picked | (bits & -bits), budget - 1))
      return true;
  return false;
}

bool singleQuery(const std::array<std::pair<int, int>, 10> &edges,
                 const Probe &p) {
  std::vector<Mask> triples;
  for (Mask t = 0; t < 1024; ++t) {
    if (std::popcount(t) != 3)
      continue;
    bool matching = true;
    for (int i = 0; i < 10; ++i)
      for (int j = 0; j < i; ++j)
        if ((t & (1u << i)) && (t & (1u << j)) &&
            (edges[i].first == edges[j].first ||
             edges[i].second == edges[j].second))
          matching = false;
    if (matching)
      triples.push_back(t);
  }
  if (triples.empty())
    return false;
  std::vector<WideMask> supports;
  std::unordered_set<WideMask> seen;
  // Enumerate by support size to discard every strict superset at insertion.
  for (int n = 1; n <= 4; ++n)
    for (int a = -1; a < 10; ++a)
      for (int b = -1; b < 10; ++b)
        for (int x = -1; x < p.nx; ++x)
          for (int y = -1; y < p.ny; ++y) {
            if ((a >= 0) + (b >= 0) + (x >= 0) + (y >= 0) != n)
              continue;
            WideMask s = 0;
            Mask h = 0;
            if (a >= 0) {
              s |= 1ULL << a;
              h |= 1u << a;
            }
            if (b >= 0) {
              s |= 1ULL << (10 + b);
              h |= 1u << b;
            }
            if (x >= 0) {
              s |= 1ULL << (20 + x);
              h |= p.rows[1u << x];
            }
            if (y >= 0) {
              s |= 1ULL << (20 + p.nx + y);
              h |= p.rows[1u << (p.nx + y)];
            }
            if (!std::all_of(triples.begin(), triples.end(),
                             [&](Mask t) { return t & h; }))
              continue;
            bool redundant = false;
            for (WideMask z = (s - 1) & s; z; z = (z - 1) & s)
              if (seen.count(z)) {
                redundant = true;
                break;
              }
            if (!redundant) {
              seen.insert(s);
              supports.push_back(s);
            }
          }
  return smallCover(supports, 0, 8);
}

int main() {
  std::array<int, 16> counts{};
  int exact = 0, combined = 0;
  std::string line;
  while (std::getline(std::cin, line)) {
    std::istringstream input(line);
    std::array<std::pair<int, int>, 10> edges;
    for (int i = 0; i < 10; ++i) {
      int a, b, x, y;
      if (!(input >> a >> b >> x >> y) || a != i || b != i || x < 0 || y < 0 ||
          x > 9 || y > 9)
        return 2;
      edges[i] = {x, y};
    }
    Probe p(edges);
    int mask = 0;
    for (int t = 1; t <= 3; ++t) {
      auto supports = p.candidates(t);
      if (hit(supports, 0, 11 - 3 * t, p.rows, false))
        mask |= 1 << (t - 1);
      if (t == 3 && hit(supports, 0, 3, p.rows, true))
        mask |= 8;
    }
    bool singles = singleQuery(edges, p);
    if ((mask & 1) && !singles)
      return 3;
    exact += singles;
    combined += mask != 0 || singles;
    ++counts[mask];
  }
  int total = 0;
  std::array<int, 4> rules{};
  for (int m = 0; m < 16; ++m) {
    total += counts[m];
    for (int i = 0; i < 4; ++i)
      if (m & (1 << i))
        rules[i] += counts[m];
  }
  std::cout << "seeds=" << total << " closed=" << total - counts[0]
            << " unresolved=" << counts[0] << " single=" << rules[0]
            << " pair=" << rules[1] << " triple=" << rules[2]
            << " projected_triple=" << rules[3] << " exact_single=" << exact
            << " union_with_exact=" << combined << '\n';
}
