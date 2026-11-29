// Read the complete orbit output of support4 on stdin. Pin one edge of color 5
// to (0,0) and enumerate all extensions of its four-color obstruction residue.
// Old labels are numbered consecutively; one fresh label per side is enough at
// each insertion because all unused vertices are interchangeable.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Mask = uint32_t;
using Edge = pair<int, int>;
struct Family {
  Edge edges[4][6]{};
  int sizes[4]{4, 4, 4, 4}, left = 0, right = 0;
  Mask usedLeft[4]{}, usedRight[4]{};
  void add(int color, int x, int y) {
    assert(sizes[color] < 6);
    assert(!(usedLeft[color] & (1u << x)) && !(usedRight[color] & (1u << y)));
    edges[color][sizes[color]++] = {x, y};
    usedLeft[color] |= 1u << x;
    usedRight[color] |= 1u << y;
    left = max(left, x);
    right = max(right, y);
  }
};
long long residuals = 0, full = 0, cuts = 0, simpleLarger = 0, solutions = 0;
array<long long, 9> surplusHistogram{};
using MixedShape = array<array<Edge, 4>, 3>;
set<MixedShape> mixedShapes;
// With one surplus edge the large row spans both shores of every obstruction
// found. Name its ends identically and minimize over all five permutations.
MixedShape mixedShape(Family const &f) {
  int d = 0;
  while (f.sizes[d] != 5)
    ++d;
  array<int, 5> p{0, 1, 2, 3, 4};
  MixedShape best{};
  bool first = true;
  do {
    array<int, 32> left{}, right{};
    left.fill(-1);
    right.fill(-1);
    for (int i = 0; i < 5; i++) {
      auto [x, y] = f.edges[d][i];
      left[x] = right[y] = p[i];
    }
    MixedShape rows{};
    int j = 0;
    for (int c = 0; c < 4; c++)
      if (c != d) {
        for (int i = 0; i < 4; i++) {
          auto [x, y] = f.edges[c][i];
          assert(left[x] >= 0 && right[y] >= 0);
          rows[j][i] = {left[x], right[y]};
        }
        sort(rows[j].begin(), rows[j].end());
        ++j;
      }
    sort(rows.begin(), rows.end());
    if (first || rows < best) {
      best = rows;
      first = false;
    }
  } while (next_permutation(p.begin(), p.end()));
  return best;
}
template <int c, bool first, class Func>
bool visit(Family const &f, Mask x, Mask y, Func &func) {
  if constexpr (c == 4) {
    func(x, y);
    return true;
  } else {
    bool found = false;
    for (int i = 0; i < f.sizes[c]; i++) {
      auto [u, v] = f.edges[c][i];
      if ((x >> u & 1) || (y >> v & 1))
        continue;
      if (visit<c + 1, first>(f, x | (1u << u), y | (1u << v), func)) {
        if constexpr (first)
          return true;
        found = true;
      }
    }
    return found;
  }
}
// Each additional edge of the fifth color must hit EVERY four-color rainbow.
// Replicate each external label five times for a size-five matching test.
bool fifthPossible(Family const &f) {
  assert(f.left + 5 < 31 && f.right + 5 < 31);
  array<Mask, 32> adj{};
  Mask allCols = ((1u << (f.right + 6)) - 1) & ~1u;
  for (int i = 1; i <= f.left + 1; i++)
    adj[i] = allCols;
  auto hit = [&](Mask left, Mask right) {
    for (int i = 1; i <= f.left + 1; i++)
      if (!(left >> i & 1))
        adj[i] &= right;
  };
  visit<0, false>(f, 0, 0, hit);
  for (int i = f.left + 2; i <= f.left + 5; i++)
    adj[i] = adj[f.left + 1];
  for (int i = 1; i <= f.left + 5; i++)
    adj[i] &= allCols;
  // Independently check the blocker matrix by forbidding a proposed pair
  // and directly searching the four prefix colors for a disjoint rainbow.
  auto ignore = [](Mask, Mask) {};
  for (int u = 1; u <= f.left + 5; u++)
    for (int v = 1; v <= f.right + 5; v++) {
      bool avoids = visit<0, true>(f, 1u << u, 1u << v, ignore);
      assert(bool((adj[u] >> v) & 1) == !avoids);
    }
  array<int, 32> owner{};
  auto augment = [&](auto &&self, int u, Mask &seen) -> bool {
    for (Mask nb = adj[u] & ~seen; nb; nb &= nb - 1) {
      int v = countr_zero(nb);
      if (seen >> v & 1)
        continue;
      seen |= 1u << v;
      if (!owner[v] || self(self, owner[v], seen)) {
        owner[v] = u;
        return true;
      }
    }
    return false;
  };
  int match = 0;
  for (int u = 1; u <= f.left + 5; u++) {
    Mask seen = 0;
    if (augment(augment, u, seen) && ++match == 5)
      return true;
  }
  return false;
}
void restore(Family const &f, int c) {
  if (c >= 2) {
    if (c == 4)
      ++full;
    if (!fifthPossible(f)) {
      ++cuts;
      return;
    }
  }
  if (c == 4) {
    ++solutions;
    cerr << "counterexample prefix\n";
    for (int k = 0; k < 4; k++) {
      for (int i = 0; i < 6; i++)
        cerr << f.edges[k][i].first << ',' << f.edges[k][i].second << ' ';
      cerr << '\n';
    }
    exit(2);
  }
  if (f.sizes[c] == 6) {
    restore(f, c + 1);
    return;
  }
  if (f.sizes[c] == 5) {
    for (int x = 0; x <= f.left + 1; x++)
      if (!(f.usedLeft[c] >> x & 1)) {
        Family g = f;
        g.add(c, x, 0);
        restore(g, c + 1);
      }
    for (int y = 1; y <= f.right + 1; y++)
      if (!(f.usedRight[c] >> y & 1)) {
        Family g = f;
        g.add(c, 0, y);
        restore(g, c + 1);
      }
    return;
  }
  for (int x = 1; x <= f.left + 1; x++)
    if (!(f.usedLeft[c] >> x & 1))
      for (int y = 1; y <= f.right + 1; y++)
        if (!(f.usedRight[c] >> y & 1)) {
          Family g = f;
          g.add(c, x, 0);
          g.add(c, 0, y);
          restore(g, c + 1);
        }
}
void residual(Family const &f, int c) {
  if (c == 4) {
    ++residuals;
    int extra = f.sizes[0] + f.sizes[1] + f.sizes[2] + f.sizes[3] - 16;
    ++surplusHistogram[extra];
    if (extra == 1)
      mixedShapes.insert(mixedShape(f));
    if (extra) {
      bool simple = true;
      for (int a = 0; a < 4; a++)
        for (int b = 0; b < a; b++)
          for (int i = 0; i < f.sizes[a]; i++)
            for (int j = 0; j < f.sizes[b]; j++)
              if (f.edges[a][i] == f.edges[b][j])
                simple = false;
      simpleLarger += simple;
    }
    restore(f, 0);
    return;
  }
  residual(f, c + 1);
  if (f.sizes[c] == 6)
    return;
  for (int x = 1; x <= f.left + 1; x++)
    if (!(f.usedLeft[c] >> x & 1))
      for (int y = 1; y <= f.right + 1; y++)
        if (!(f.usedRight[c] >> y & 1)) {
          Family g = f;
          g.add(c, x, y);
          auto ignore = [](Mask, Mask) {};
          if (!visit<0, true>(g, 0, 0, ignore))
            residual(g, c);
        }
}
int main() {
  string line;
  size_t orbits = 0;
  bool complete = false;
  while (getline(cin, line)) {
    if (line.starts_with("prefixes ")) {
      istringstream ss(line.substr(line.rfind(' ') + 1));
      size_t reported;
      if (complete || !(ss >> reported) || reported != orbits)
        return 1;
      complete = true;
      continue;
    }
    if (complete || !line.starts_with("orbit "))
      return 1;
    ++orbits;
    string payload = line.substr(line.find(':') + 1);
    for (char &ch : payload)
      if (ch == '[' || ch == ']' || ch == ',')
        ch = ' ';
    istringstream ss(payload);
    Family f;
    fill(f.sizes, f.sizes + 4, 0);
    array<int, 20> ls{}, rs{};
    int nl = 0, nr = 0;
    for (int c = 0; c < 4; c++)
      for (int slot = 0; slot < 4; slot++) {
        int x, y;
        if (!(ss >> x >> y) || x < 0 || x >= 20 || y < 0 || y >= 20)
          return 1;
        if (!ls[x])
          ls[x] = ++nl;
        if (!rs[y])
          rs[y] = ++nr;
        f.add(c, ls[x], rs[y]);
      }
    string extra;
    if (ss >> extra)
      return 1;
    residual(f, 0);
  }
  cout << "orbits " << orbits << " complete " << complete << " residuals "
       << residuals << " simple enlarged " << simpleLarger << " full prefixes "
       << full << " pruned nodes " << cuts << " counterexamples " << solutions
       << '\n';
  cout << "residuals by surplus:";
  for (auto v : surplusHistogram)
    cout << " " << v;
  cout << '\n';
  cout << "mixed (4,4,4,5) orbits " << mixedShapes.size() << '\n';
  return complete ? 0 : 1;
}
