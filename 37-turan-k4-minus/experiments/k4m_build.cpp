// Edge bits in colexicographic order: triples incident with the last vertex
// come last.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>
using Mask = std::uint64_t;
using Triple = std::array<int, 3>;
int bit[8][8][8];
std::vector<Triple> triples;

Mask canonical(Mask h, int n) {
  // Degree sorting is invariant. Only permute vertices of the same degree.
  std::array<int, 8> degrees{}, p{};
  std::vector<Triple> edges;
  for (auto t : triples)
    if ((h >> bit[t[0]][t[1]][t[2]]) & 1) {
      edges.push_back(t);
      for (int v : t)
        ++degrees[v];
    }
  for (int i = 0; i < n; ++i)
    p[i] = i;
  std::sort(p.begin(), p.begin() + n, [&](int a, int b) {
    return std::pair(degrees[a], a) < std::pair(degrees[b], b);
  });
  Mask best = ~Mask(0);
  auto groups = [&](auto &&self, int first) -> void {
    if (first == n) {
      int inv[8];
      for (int i = 0; i < n; ++i)
        inv[p[i]] = i;
      Mask m = 0;
      for (auto [a, b, c] : edges)
        m |= Mask(1) << bit[inv[a]][inv[b]][inv[c]];
      best = std::min(best, m);
      return;
    }
    int end = first + 1;
    while (end < n && degrees[p[end]] == degrees[p[first]])
      ++end;
    do {
      self(self, end);
    } while (std::next_permutation(p.begin() + first, p.begin() + end));
  };
  groups(groups, 0);
  return best;
}

int main(int argc, char **argv) {
  int limit = argc == 2 ? std::stoi(argv[1]) : 7;
  if (limit < 3 || limit > 8)
    return 2;
  for (int c = 2; c < limit; ++c)
    for (int b = 1; b < c; ++b)
      for (int a = 0; a < b; ++a) {
        Triple t{a, b, c};
        int id = triples.size();
        triples.push_back(t);
        do {
          bit[t[0]][t[1]][t[2]] = id;
        } while (std::next_permutation(t.begin(), t.end()));
      }
  std::set<Mask> hosts{0};
  for (int n = 3; n <= limit; ++n) {
    std::set<Mask> next;
    int v = n - 1;
    Mask stars[8]{};
    for (auto t : triples)
      if (t[2] < n)
        for (int i : t)
          stars[i] |= Mask(1) << bit[t[0]][t[1]][t[2]];
    for (Mask h : hosts) {
      auto extend = [&](auto &&self, int a, int b, Mask mask) -> void {
        if (b == v) {
          // Every isomorphism class has a maximum-degree last vertex.
          int newDegree = std::popcount(mask ^ h);
          for (int i = 0; i < v; ++i)
            if (std::popcount(mask & stars[i]) > newDegree)
              return;
          next.insert(canonical(mask, n));
          return;
        }
        int na = a + 1, nb = b;
        if (na == b) {
          na = 0;
          ++nb;
        }
        self(self, na, nb, mask);
        for (int c = 0; c < v; ++c)
          if (c != a && c != b) {
            int count = 0;
            for (auto id : {bit[a][b][c], bit[a][v][c], bit[b][v][c]})
              count += (mask >> id) & 1;
            if (count >= 2)
              return;
          }
        self(self, na, nb, mask | (Mask(1) << bit[a][b][v]));
      };
      extend(extend, 0, 1, h);
    }
    hosts = std::move(next);
    std::cerr << n << " " << hosts.size() << "\n";
    for (Mask h : hosts)
      std::cout << n << " " << h << "\n";
  }
}
