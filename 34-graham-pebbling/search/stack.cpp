// Enumerate the configurations not already settled by a single simple path.
// All labels in the input graph lists follow Pulaj, Wood and Yerger
// (one-based).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Row = array<int, 64>;
const vector<vector<pair<int, int>>> edges = {{{1, 2},
                                               {2, 3},
                                               {3, 4},
                                               {4, 5},
                                               {5, 6},
                                               {6, 7},
                                               {7, 1},
                                               {3, 6},
                                               {3, 8},
                                               {4, 7},
                                               {5, 7},
                                               {5, 8},
                                               {7, 8}},
                                              {{1, 2},
                                               {1, 6},
                                               {2, 3},
                                               {2, 6},
                                               {3, 4},
                                               {3, 7},
                                               {4, 5},
                                               {4, 7},
                                               {4, 8},
                                               {5, 6},
                                               {6, 7},
                                               {6, 8}},
                                              {{1, 2},
                                               {1, 6},
                                               {2, 3},
                                               {3, 4},
                                               {3, 7},
                                               {3, 5},
                                               {4, 5},
                                               {4, 7},
                                               {4, 8},
                                               {5, 6},
                                               {5, 8},
                                               {6, 7},
                                               {6, 8},
                                               {7, 8}}};
struct Product {
  array<vector<int>, 64> adj;
  array<Row, 64> dist;
  Product(int a, int b) {
    auto edge = [&](int x, int y) {
      adj[x].push_back(y);
      adj[y].push_back(x);
    };
    for (int i = 0; i < 8; ++i) {
      for (auto [x, y] : edges[a])
        edge(8 * (x - 1) + i, 8 * (y - 1) + i);
      for (auto [x, y] : edges[b])
        edge(8 * i + x - 1, 8 * i + y - 1);
    }
    for (int s = 0; s < 64; ++s) {
      dist[s].fill(100);
      dist[s][s] = 0;
      vector<int> q{s};
      for (size_t i = 0; i < q.size(); ++i)
        for (int u : adj[q[i]])
          if (dist[s][u] == 100) {
            dist[s][u] = dist[s][q[i]] + 1;
            q.push_back(u);
          }
    }
  }
};
// Canonical directed graph of a factor, retaining just its shortest-path arcs.
// Isomorphic intervals give identical product searches even if lateral edges
// differ.
uint64_t intervalKey(int graph, int s, int r) {
  int d[8][8];
  bool edge[8][8]{};
  for (auto [a, b] : edges[graph])
    edge[a - 1][b - 1] = edge[b - 1][a - 1] = true;
  for (int i = 0; i < 8; ++i)
    for (int j = 0; j < 8; ++j)
      d[i][j] = i == j ? 0 : edge[i][j] ? 1 : 99;
  for (int k = 0; k < 8; ++k)
    for (int i = 0; i < 8; ++i)
      for (int j = 0; j < 8; ++j)
        d[i][j] = min(d[i][j], d[i][k] + d[k][j]);
  if (d[s][r] != 3)
    throw logic_error("endpoint distance");
  for (int i = 0; i < 8; ++i)
    if (d[s][i] + d[i][r] != 3)
      throw logic_error("non-geodesic vertex");
  array<int, 8> p{0, 1, 2, 3, 4, 5, 6, 7};
  uint64_t best = UINT64_MAX;
  do {
    if (p[s] != 0 || p[r] != 7)
      continue;
    uint64_t bits = 0;
    for (int i = 0; i < 8; ++i)
      for (int j = 0; j < 8; ++j)
        if (edge[i][j] && d[s][j] == d[s][i] + 1)
          bits |= uint64_t(1) << (8 * p[i] + p[j]);
    best = min(best, bits);
  } while (next_permutation(p.begin(), p.end()));
  return best;
}
struct Search {
  const Product &g;
  int s, r, gap;
  Row c{}, cap{};
  vector<int> vertices, order;
  array<vector<int>, 64> meeting;
  array<vector<int>, 64> paid;
  Row bestWithoutLast{};
  long long leaves = 0, unresolved = 0;
  mt19937 rng{20261128};
  Search(const Product &graph, int source, int root, int k)
      : g(graph), s(source), r(root), gap(k) {
    c[s] = 64 - gap;
    for (int v = 0; v < 64; ++v) {
      order.push_back(v);
      if (v == s || v == r)
        continue;
      cap[v] = (1 << g.dist[r][v]) - 1;
      if (g.dist[s][v] + g.dist[r][v] == 6)
        cap[v] = min(cap[v], (gap - 1) >> g.dist[s][v]);
      if (cap[v])
        vertices.push_back(v);
    }
    sort(order.begin(), order.end(),
         [&](int a, int b) { return g.dist[r][a] > g.dist[r][b]; });
    sort(vertices.begin(), vertices.end(),
         [&](int a, int b) { return cap[a] < cap[b]; });
    for (int u : vertices)
      for (int m = 0; m < 64; ++m)
        if (m != s && m != r && g.dist[s][u] + g.dist[u][m] == g.dist[s][m])
          meeting[u].push_back(m);
  }
  bool path() const {
    Row carried = c;
    for (int v : order)
      for (int u : g.adj[v])
        if (g.dist[r][u] < g.dist[r][v])
          carried[u] = max(carried[u], c[u] + carried[v] / 2);
    return carried[r] > 0;
  }
  // Spending one of the B packets at m on vertex u leaves the best B-1
  // discounts from already assigned vertices available. Any larger stock
  // at u would therefore finish the root using this meeting point.
  int remainingCap(int u) const {
    int upper = cap[u], weight = 1 << g.dist[s][u];
    for (int m : meeting[u]) {
      int slack = gap - 1 - bestWithoutLast[m];
      if (slack < (1 << g.dist[s][m]))
        upper = min(upper, slack / weight);
    }
    return upper;
  }
  void update(int u, int n, bool insert) {
    for (int m : meeting[u]) {
      int discount = min(1 << g.dist[s][m], n << g.dist[s][u]);
      auto &a = paid[m];
      auto it = lower_bound(a.begin(), a.end(), discount, greater<int>());
      if (insert)
        a.insert(it, discount);
      else
        a.erase(it);
      int count = min(int(a.size()), (1 << g.dist[r][m]) - 1);
      bestWithoutLast[m] = accumulate(a.begin(), a.begin() + count, 0);
    }
  }
  // Construct discounted single pebbles bottom-up on a rooted tree. Two
  // entries consumed at a child make one pebble at its parent. Missing
  // entries can always be bought independently from the distinguished pile.
  bool pricedTree() {
    for (int trial = 0; trial < 48; ++trial) {
      array<vector<int>, 64> offers;
      for (int v : order) {
        int price = 1 << g.dist[s][v];
        auto &values = offers[v];
        if (v != s)
          values.insert(values.end(), c[v], 0);
        if (values.empty())
          continue;
        sort(values.begin(), values.end());
        if (v == r) {
          if (values.front() <= c[s])
            return true;
          break;
        }
        if (values.size() % 2)
          values.push_back(price);
        vector<int> parents;
        for (int u : g.adj[v])
          if (g.dist[r][u] < g.dist[r][v])
            parents.push_back(u);
        for (size_t j = 0; j < values.size(); j += 2) {
          int cost = values[j] + values[j + 1];
          int u = parents[rng() % parents.size()];
          if (cost < (1 << g.dist[s][u]))
            offers[u].push_back(cost);
        }
      }
    }
    return false;
  }
  void walk(int index, int left) {
    if (left == 0) {
      if (path())
        return;
      ++leaves;
      if (!pricedTree()) {
        ++unresolved;
        if (unresolved == 1) {
          cout << "candidate " << s << " " << r;
          for (int x : c)
            cout << " " << x;
          cout << '\n';
        }
      }
      return;
    }
    Row upper{};
    int available = 0;
    for (int i = index; i < int(vertices.size()); ++i) {
      upper[i] = remainingCap(vertices[i]);
      available += upper[i];
    }
    for (int i = index; i < int(vertices.size()) && available >= left; ++i) {
      int v = vertices[i];
      available -= upper[i];
      for (int n = max(1, left - available); n <= min(upper[i], left); ++n) {
        c[v] = n;
        update(v, n, true);
        walk(i + 1, left - n);
        update(v, n, false);
        c[v] = 0;
      }
    }
  }
};
int main(int argc, char **argv) {
  if (argc != 2)
    return 1;
  int gap = atoi(argv[1]);
  if (gap < 1 || gap > 32)
    return 1;
  map<pair<uint64_t, uint64_t>, pair<long long, long long>> cache;
  for (int a = 0; a < 3; ++a)
    for (int b = a; b < 3; ++b) {
      Product g(a, b);
      long long leaves = 0, unresolved = 0;
      int pairs = 0;
      for (int r = 0; r < 64; ++r)
        for (int s = 0; s < 64; ++s)
          if (g.dist[s][r] == 6) {
            uint64_t k1 = intervalKey(a, s / 8, r / 8),
                     k2 = intervalKey(b, s % 8, r % 8);
            auto key = make_pair(min(k1, k2), max(k1, k2));
            if (!cache.count(key)) {
              Search x(g, s, r, gap);
              x.walk(0, gap);
              cache[key] = {x.leaves, x.unresolved};
            }
            leaves += cache[key].first;
            unresolved += cache[key].second;
            ++pairs;
          }
      cout << "product " << a + 1 << " " << b + 1 << " gap " << gap
           << " diametral " << pairs << " beyond-midpoint " << leaves
           << " unresolved " << unresolved << endl;
    }
}
