// Classify connected order-eight graphs by edge-minimal spanning Class-0
// subgraphs.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int N = 8;
struct Graph {
  string code;
  array<int, N> mask{}, degree{};
  array<array<int, N>, N> dist{};
  int edges = 0;
  explicit Graph(string input) : code(input) {
    if (code.size() != 6 || code.front() != 'G')
      throw invalid_argument("expected order-eight graph6");
    int k = 0;
    for (int v = 1; v < N; ++v)
      for (int u = 0; u < v; ++u, ++k) {
        if (!((code[1 + k / 6] - 63) & (32 >> (k % 6))))
          continue;
        mask[v] |= 1 << u;
        mask[u] |= 1 << v;
        ++degree[v];
        ++degree[u];
        ++edges;
      }
    for (int u = 0; u < N; ++u)
      for (int v = 0; v < N; ++v)
        dist[u][v] = u == v ? 0 : ((mask[u] >> v) & 1) ? 1 : 99;
    for (int m = 0; m < N; ++m)
      for (int u = 0; u < N; ++u)
        for (int v = 0; v < N; ++v)
          dist[u][v] = min(dist[u][v], dist[u][m] + dist[m][v]);
  }
};

bool contains(const Graph &big, const Graph &small) {
  if (small.edges > big.edges)
    return false;
  array<int, N> order, image{}, options{};
  iota(order.begin(), order.end(), 0);
  for (int u = 0; u < N; ++u)
    for (int v = 0; v < N; ++v)
      if (small.degree[u] <= big.degree[v])
        options[u] |= 1 << v;
  sort(order.begin(), order.end(),
       [&](int u, int v) { return small.degree[u] > small.degree[v]; });
  auto visit = [&](auto &visit, int index, int used) -> bool {
    if (index == N)
      return true;
    int u = order[index], candidates = options[u] & ~used;
    for (int j = 0; j < index; ++j)
      if (small.mask[u] & (1 << order[j]))
        candidates &= big.mask[image[order[j]]];
    while (candidates) {
      int bit = candidates & -candidates;
      image[u] = __builtin_ctz((unsigned)bit);
      if (visit(visit, index + 1, used | bit))
        return true;
      candidates ^= bit;
    }
    return false;
  };
  return visit(visit, 0, 0);
}

struct RootCheck {
  const Graph &g;
  int r, target;
  unordered_map<uint64_t, bool> memo;
  bool solvable(uint64_t c) {
    if (((c >> (5 * r)) & 31) >= unsigned(target))
      return true;
    auto item = memo.find(c);
    if (item != memo.end())
      return item->second;
    for (int u = 0; u < N; ++u)
      if (((c >> (5 * u)) & 31) >= unsigned(target) * (1U << g.dist[u][r]))
        return true;
    // Try distance-reducing moves first, then every remaining legal move.
    for (int greedy : {1, 0})
      for (int u = 0; u < N; ++u) {
        if (((c >> (5 * u)) & 31) < 2)
          continue;
        for (int v = 0; v < N; ++v)
          if ((g.mask[u] & (1 << v)) &&
              (g.dist[v][r] < g.dist[u][r]) == greedy) {
            auto next = c - (uint64_t(2) << (5 * u)) + (uint64_t(1) << (5 * v));
            if (solvable(next)) {
              memo[c] = true;
              return true;
            }
          }
      }
    memo[c] = false;
    return false;
  }
  bool enumerate(int u, int left, uint64_t c) {
    if (u == N)
      return left != 0 || solvable(c);
    // Piles at this cap already solve by the shortest path to the root.
    int cap = min(left, (1 << g.dist[u][r]) - 1);
    for (int k = 0; k <= cap; ++k)
      if (!enumerate(u + 1, left - k, c + (uint64_t(k) << (5 * u))))
        return false;
    return true;
  }
  bool supported(int u, int left, int sites, uint64_t c) {
    if (left < sites || N - u < sites)
      return true;
    if (u == N)
      return left != 0 || sites != 0 || solvable(c);
    int cap = min(left, (target << g.dist[u][r]) - 1);
    for (int k = 0; k <= cap; ++k) {
      if (k && !sites)
        break;
      if (!supported(u + 1, left - k, sites - (k != 0),
                     c + (uint64_t(k) << (5 * u))))
        return false;
    }
    return true;
  }
};

bool class0(const Graph &g) {
  for (auto &row : g.dist)
    for (int d : row)
      if (d > 3)
        return false;
  for (int r = 0; r < N; ++r) {
    RootCheck check{g, r, 1, {}};
    if (!check.enumerate(0, N, 0))
      return false;
  }
  return true;
}
bool two(const Graph &g, int offset) {
  for (int r = 0; r < N; ++r) {
    RootCheck check{g, r, 2, {}};
    for (int q : {5, 6, 4, 3, 2, 1, 7, 8})
      if (!check.supported(0, 16 - q + offset, q, 0))
        return false;
  }
  return true;
}
int main(int argc, char **argv) {
  if (argc < 2 || argc > 3)
    return 1;
  bool classifyTwo = argc == 3 && string(argv[2]) == "--lemke";
  ifstream input(argv[1]);
  vector<Graph> graphs, minima;
  for (string s; getline(input, s);)
    graphs.emplace_back(s);
  if (graphs.size() != 11117)
    throw runtime_error("expected McKay's 11117 connected graphs");
  stable_sort(graphs.begin(), graphs.end(),
              [](auto &a, auto &b) { return a.edges < b.edges; });
  int count = 0, lemke = 0, extra = 0;
  vector<Graph> positiveTwo;
  for (auto &g : graphs) {
    auto spans = [&](const Graph &h) { return contains(g, h); };
    if (!any_of(minima.begin(), minima.end(), spans)) {
      if (!class0(g))
        continue;
      minima.push_back(g);
      if (!classifyTwo)
        cout << g.code << '\n';
    }
    ++count;
    if (!classifyTwo || any_of(positiveTwo.begin(), positiveTwo.end(), spans))
      continue;
    if (two(g, 1)) {
      positiveTwo.push_back(g);
      continue;
    }
    ++lemke;
    if (!two(g, 2))
      ++extra;
    if (!two(g, 3))
      throw runtime_error("larger deficit found on " + g.code);
    cout << g.code << '\n';
  }
  cerr << graphs.size() << " connected, " << count << " Class 0, "
       << minima.size() << " minimal\n";
  if (classifyTwo)
    cerr << lemke << " fail two-pebbling; " << extra << " also fail offset 2\n";
}
