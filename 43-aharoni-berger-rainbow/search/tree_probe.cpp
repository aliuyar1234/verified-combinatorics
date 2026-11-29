// Branch on endpoint equalities required to destroy a candidate rainbow.
// Compile with c++ -O3 -std=c++20. Usage: ./tree_probe n budget
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdlib>
#include <iostream>

using namespace std;
constexpr int MaxN = 8, MaxE = MaxN * (MaxN + 1);
struct State {
  array<array<unsigned char, MaxE>, 2> label{}, colors{};
};
struct Branch {
  int side, a, b;
};
struct Choice {
  array<Branch, MaxN *(MaxN - 1)> cases{};
  int count = 100, score = -1;
};
int n, m;
long long visited = 0, limit, terminal = 0, closed = 0;
int maxdepth = 0;
array<int, MaxN> pick{};
int colorCount(unsigned mask) { return std::popcount(mask); }
void choose(const State &s, int c, Choice &p, int weight, Choice &best) {
  if (p.count > best.count || (best.count == 0))
    return;
  if (c == n) {
    if (p.count < best.count ||
        (p.count == best.count && weight > best.score)) {
      best = p;
      best.score = weight;
    }
    return;
  }
  // Edges whose two endpoint classes are singletons are interchangeable within
  // this color.
  bool fresh = false;
  for (int i = c * m; i < (c + 1) * m; i++) {
    bool singleton = (colorCount(s.colors[0][s.label[0][i]]) +
                          colorCount(s.colors[1][s.label[1][i]]) ==
                      2);
    if (singleton && fresh)
      continue;
    fresh |= singleton;
    int before = p.count, gain = 0;
    bool ok = true;
    for (int j = 0; j < c && ok; j++)
      for (int d = 0; d != 2; d++) {
        int a = s.label[d][i], b = s.label[d][pick[j]];
        if (a == b) {
          ok = false;
          break;
        }
        int x = s.colors[d][a], y = s.colors[d][b];
        // Merging classes with a common color would destroy that color's
        // matching.
        if (x & y)
          continue;
        p.cases[p.count++] = {d, a, b};
        gain += colorCount(x) * colorCount(y);
      }
    if (ok) {
      pick[c] = i;
      choose(s, c + 1, p, weight + gain, best);
    }
    p.count = before;
  }
}
bool prove(const State &s, int depth) {
  if (visited >= limit)
    return false;
  visited++;
  maxdepth = max(maxdepth, depth);
  Choice p, best;
  p.count = 0;
  choose(s, 0, p, 0, best);
  if (best.count == 100) {
    cerr << "potential counterexample at depth " << depth << "\n";
    for (int c = 0; c < n; c++) {
      cerr << "color " << c << ':';
      for (int i = c * m; i < (c + 1) * m; i++)
        cerr << " (" << int(s.label[0][i]) << ',' << int(s.label[1][i]) << ')';
      cerr << '\n';
    }
    exit(2);
  }
  if (best.count == 0)
    terminal++;
  for (int j = 0; j < best.count; j++) {
    auto [d, a, b] = best.cases[j];
    State t = s;
    t.colors[d][a] |= t.colors[d][b];
    for (int i = 0; i < n * m; i++)
      if (t.label[d][i] == b)
        t.label[d][i] = a;
    if (!prove(t, depth + 1))
      return false;
  }
  closed++;
  return true;
}
int main(int argc, char **argv) {
  if (argc != 3)
    return 1;
  n = atoi(argv[1]);
  limit = atoll(argv[2]);
  if (n < 2 || n > MaxN || limit < 1)
    return 1;
  m = n + 1;
  State s;
  for (int i = 0; i < n * m; i++)
    for (int d = 0; d < 2; d++) {
      s.label[d][i] = i;
      s.colors[d][i] = 1 << (i / m);
    }
  auto start = chrono::steady_clock::now();
  bool complete = prove(s, 0);
  cout << "n=" << n << " complete=" << complete << " nodes=" << visited
       << " leaves=" << terminal << " closed_subtrees=" << closed
       << " depth=" << maxdepth << " seconds="
       << chrono::duration<double>(chrono::steady_clock::now() - start).count()
       << "\n";
}
