// Lift a complete catalogue of bad (N-1)-color, size-(M-2) families to
// bad N-color, size-M families. The input lists all orbits from support4
// or a previous stage. Program arguments: N M simple (0 or 1).
// To see every extension, pin one new-color edge to (0,0). Its two endpoints
// remove at most two edges per old color. Choose M-2 of the remaining edges
// in each color, expose all possible further retained edges, and put back
// every possible pair of edges incident to the anchor.
#include "support_iso.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
using namespace std;
using Mask = uint64_t;
using Edge = pair<int, int>;
using Links = array<Mask, 48>;
int m, n;
long long included, states, cuts, emitted, done, screenedOut, rootTests;
bool simple = true;
struct Family {
  array<array<Edge, 7>, 6> rows{};
  int size[6]{}, left = 0, right = 0;
  Mask lu[6]{}, ru[6]{};
  Links adj{};
  bool possible(int c, int x, int y) const {
    return !(lu[c] >> x & 1) && !(ru[c] >> y & 1) &&
           (!simple || !(adj[x] >> y & 1));
  }
  void add(int c, int x, int y) {
    assert(possible(c, x, y));
    rows[c][size[c]++] = {x, y};
    lu[c] |= 1ULL << x;
    ru[c] |= 1ULL << y;
    adj[x] |= 1ULL << y;
    left = max(left, x);
    right = max(right, y);
  }
};
bool rainbow(Family const &s, int c, Mask l, Mask r, int stop = -1) {
  if (c == (stop < 0 ? n - 1 : stop))
    return true;
  for (int k = 0; k < s.size[c]; k++) {
    auto [x, y] = s.rows[c][k];
    if (!(l >> x & 1) && !(r >> y & 1) &&
        rainbow(s, c + 1, l | 1ULL << x, r | 1ULL << y, stop))
      return true;
  }
  return false;
}
SupportOrbits<5, 5> catalog55;
long long positives = 0;
void print(Family const &f) {
  ++positives;
  assert(!rainbow(f, 0, 0, 0, n));
  if (n == 5 && m == 5) {
    std::array<std::array<Edge, 5>, 5> q{};
    for (int c = 0; c < 5; c++)
      for (int i = 0; i < 5; i++)
        q[c][i] = f.rows[c][i];
    if (!catalog55.insert(q))
      return;
  }
  ++emitted;
  cout << "orbit " << emitted << ":";
  for (int c = 0; c < n; c++) {
    cout << " [";
    for (int i = 0; i < m; i++)
      cout << f.rows[c][i].first << "," << f.rows[c][i].second << " ";
    cout << "]";
  }
  cout << "\n";
}
void finalRow(Family const &f, Links const &a, int lmax, int rmax, int start) {
  if (f.size[n - 1] == m) {
    print(f);
    return;
  }
  int missing = m - f.size[n - 1];
  for (int u = start; u <= lmax + 1; u++)
    for (Mask cols = a[u]; cols; cols &= cols - 1) {
      int v = countr_zero(cols);
      int x = u == lmax + 1 ? max(lmax, f.left) + 1 : u;
      int y = v == rmax + 1 ? max(rmax, f.right) + 1 : v;
      if (!f.possible(n - 1, x, y))
        continue;
      Family g = f;
      g.add(n - 1, x, y);
      // For the single fresh-left representative, only advance its right
      // partner in later steps. Repeated fresh-fresh pairs use new names.
      if (u == lmax + 1) {
        auto b = a;
        if (v != rmax + 1)
          b[u] &= ~((1ULL << (v + 1)) - 1);
        if (missing > 1 && !b[u])
          continue;
        finalRow(g, b, lmax, rmax, u);
      } else
        finalRow(g, a, lmax, rmax, u + 1);
    }
}
// If a rainbow avoids a proposed pair, every other possible blocker on
// that left vertex must use a right endpoint of this same rainbow. Return
// those right endpoints; the high bit marks the empty recursive suffix.
Mask witness(Family const &f, int c, Mask left, Mask right) {
  if (c == n - 1)
    return 1ULL << 63;
  for (int i = 0; i < f.size[c]; i++) {
    auto [x, y] = f.rows[c][i];
    if ((left >> x & 1) || (right >> y & 1))
      continue;
    auto w = witness(f, c + 1, left | 1ULL << x, right | 1ULL << y);
    if (w)
      return w | (1ULL << y);
  }
  return 0;
}
bool admissible(Family const &f, bool output) {
  // If the old colors have no rainbow yet, the blocker test cannot prune.
  if (!output && !rainbow(f, 0, 0, 0))
    return true;
  Links a{};
  for (int x = 1; x <= f.left + 1; x++) {
    Mask candidates = (1ULL << (f.right + 2)) - 2;
    if (simple)
      candidates &= ~f.adj[x];
    while (candidates) {
      int y = countr_zero(candidates);
      candidates &= candidates - 1;
      Mask right = witness(f, 0, 1ULL << x, 1ULL << y);
      if (right)
        candidates &= right;
      else
        a[x] |= 1ULL << y;
    }
  }
  // The unused labels on either side are all interchangeable. One label
  // represents them during enumeration; for the matching-size test we
  // give this label M-1 separate copies.
  if (output) {
    Family g = f;
    g.add(n - 1, 0, 0);
    finalRow(g, a, f.left, f.right, 1);
    return true;
  }
  for (int x = 1; x <= f.left + 1; x++)
    if (a[x] >> (f.right + 1) & 1)
      for (int y = f.right + 2; y <= f.right + m - 1; y++)
        a[x] |= 1ULL << y;
  for (int x = f.left + 2; x <= f.left + m - 1; x++)
    a[x] = a[f.left + 1];
  int owners[48]{};
  auto augment = [&](auto &&self, int u, Mask &seen) -> bool {
    for (Mask b = a[u] & ~seen; b; b &= b - 1) {
      int v = countr_zero(b);
      if (seen >> v & 1)
        continue;
      seen |= 1ULL << v;
      if (!owners[v] || self(self, owners[v], seen)) {
        owners[v] = u;
        return true;
      }
    }
    return false;
  };
  int k = 0;
  for (int x = 1; x <= f.left + m - 1; x++) {
    Mask seen = 0;
    if (augment(augment, x, seen) && ++k == m - 1)
      return true;
  }
  return false;
}
template <class Next>
void restoreChoices(Family const &f, int c, Next const &next) {
  // The current row starts with retained edges that avoid the anchor.
  int d = m - f.size[c];
  if (d == 0) {
    next(f);
    return;
  }
  if (d == 1) {
    for (int x = 0; x <= f.left + 1; x++)
      if ((!simple || x) && f.possible(c, x, 0)) {
        Family g = f;
        g.add(c, x, 0);
        next(g);
      }
    for (int y = 1; y <= f.right + 1; y++)
      if (f.possible(c, 0, y)) {
        Family g = f;
        g.add(c, 0, y);
        next(g);
      }
  } else {
    for (int x = 1; x <= f.left + 1; x++)
      if (f.possible(c, x, 0))
        for (int y = 1; y <= f.right + 1; y++)
          if (f.possible(c, 0, y)) {
            Family g = f;
            g.add(c, x, 0);
            g.add(c, 0, y);
            next(g);
          }
  }
  // Increase the exact retained row by one. No retained rainbow can avoid
  // the fixed last-color edge. Repeated generation is harmless.
  for (int x = 1; x <= f.left + 1; x++)
    for (int y = 1; y <= f.right + 1; y++)
      if (f.possible(c, x, y)) {
        Family g = f;
        g.add(c, x, y);
        if (!rainbow(g, 0, 1, 1))
          restoreChoices(g, c, next);
      }
}
void nextColor(Family const &f, int c) {
  ++states;
  if (c >= 1 && !admissible(f, false)) {
    ++cuts;
    return;
  }
  if (c == n - 1) {
    admissible(f, true);
    return;
  }
  restoreChoices(f, c, [&](Family const &g) { nextColor(g, c + 1); });
}
// All four core colors have equal size. Any color may be restored first.
// A valid extension must survive the blocker test for each color separately.
// Use the most constrained color first, and discard a core if none of its
// choices for any one color can work.
bool orderColors(Family &f) {
  array<pair<long long, int>, 4> scores{};
  for (int c = 0; c < 4; c++) {
    long long count = 0;
    restoreChoices(f, c, [&](Family const &g) {
      ++rootTests;
      if (admissible(g, false))
        ++count;
    });
    if (count == 0) {
      ++screenedOut;
      return false;
    }
    scores[c] = {count, c};
  }
  sort(scores.begin(), scores.end());
  auto original = f;
  for (int c = 0; c < 4; c++) {
    int k = scores[c].second;
    f.rows[c] = original.rows[k];
    f.lu[c] = original.lu[k];
    f.ru[c] = original.ru[k];
  }
  return true;
}
int main(int argc, char **argv) {
  if (argc != 4) {
    cerr << "usage: support_stage colors size simple[0|1]\n";
    return 1;
  }
  n = stoi(argv[1]);
  m = stoi(argv[2]);
  if ((n != 5 || (m != 5 && m != 6)) && (n != 6 || m != 7))
    return 1;
  if (string(argv[3]) != "0" && string(argv[3]) != "1")
    return 1;
  simple = stoi(argv[3]);
  bool complete = false;
  string line;
  while (getline(cin, line)) {
    if (line.starts_with("prefixes ") || line.starts_with("stage ")) {
      if (complete || line.find(" orbits ") == string::npos)
        return 1;
      if (stoll(line.substr(line.rfind(' ') + 1)) != done)
        return 1;
      if (line.starts_with("stage ")) {
        istringstream metadata(line);
        string tag, modeTag, orbitsTag;
        int colors, size, mode;
        long long count;
        if (!(metadata >> tag >> colors >> size >> modeTag >> mode >>
              orbitsTag >> count) ||
            colors != n - 1 || size != m - 2 || modeTag != "simple" ||
            orbitsTag != "orbits" || (mode != 0 && mode != 1) ||
            (!simple && mode))
          return 1;
      } else if (n != 5) {
        return 1;
      }
      complete = true;
      continue;
    }
    if (complete || !line.starts_with("orbit ") ||
        line.find(':') == string::npos)
      return 1;
    ++done;
    if (stoll(line.substr(6, line.find(':') - 6)) != done)
      return 1;
    string s = line.substr(line.find(':') + 1);
    for (auto &ch : s)
      if (ch == ',' || ch == '[' || ch == ']')
        ch = ' ';
    istringstream ss(s);
    Family f;
    array<int, 48> l{}, r{};
    int nl = 0, nr = 0;
    bool ok = true;
    for (int c = 0; c < n - 1; c++)
      for (int i = 0; i < m - 2; i++) {
        int x, y;
        if (!(ss >> x >> y) || x < 0 || x >= 48 || y < 0 || y >= 48)
          return 1;
        if (!l[x])
          l[x] = ++nl;
        if (!r[y])
          r[y] = ++nr;
        if (ok && f.possible(c, l[x], r[y]))
          f.add(c, l[x], r[y]);
        else
          ok = false;
      }
    string surplus;
    if (ss >> surplus)
      return 1;
    if (!ok)
      continue;
    ++included;
    if (simple || n != 5 || m != 5 || orderColors(f))
      nextColor(f, 0);
    if (included % 5000 == 0)
      cerr << done << " included " << included << " states " << states
           << " found " << emitted << endl;
  }
  if (!complete) {
    cerr << "incomplete input catalogue\n";
    return 1;
  }
  cout << "stage " << n << " " << m << " simple " << simple << " orbits "
       << emitted << endl;
  cerr << "cores " << done << " included " << included << " states " << states
       << " cuts " << cuts << " root tests " << rootTests << " screened cores "
       << screenedOut << " positive " << positives << " emitted " << emitted
       << endl;
}
