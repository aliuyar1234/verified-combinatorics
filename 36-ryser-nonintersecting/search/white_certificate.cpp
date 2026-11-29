// Convert a forcing tree to finite-domain refutations for Lean's local checker.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>

using Mask = unsigned __int128;
using Row = std::array<int, 4>;
using Board = std::vector<Row>;
using Pair = std::pair<Row, Row>;
constexpr Mask half = (Mask(1) << 64) - 1;
constexpr Mask slot(int p) { return Mask(65535) << (16 * p); }
constexpr Mask bit(int p, int v) { return Mask(1) << (16 * p + v); }
Row unpack(int n) {
  return {n % 16, (n >> 4) % 16, (n >> 8) % 16, (n >> 12) % 16};
}
Mask bits(Row r) {
  Mask m = 0;
  for (int p = 0; p < 4; ++p)
    m |= bit(p, r[p]);
  return m;
}
void add(Board &b, Row r) {
  if (std::find(b.begin(), b.end(), r) == b.end())
    b.push_back(r);
}

struct Builder {
  std::istream &tree;
  std::ostream &out;
  size_t total = 0;
  void visit(const Board &b) {
    char kind;
    int n;
    if (!(tree >> kind >> n) || (kind != 'P' && kind != 'S'))
      throw std::runtime_error("bad node");
    bool pair = kind == 'P';
    Row d{};
    for (auto r : b)
      for (int p = 0; p < 4; ++p)
        d[p] = std::max(d[p], r[p] + 1);
    if (*std::max_element(d.begin(), d.end()) >= 16)
      throw std::runtime_error("too many labels");
    Mask domain = 0;
    for (int p = 0; p < 4; ++p)
      domain |= ((Mask(1) << (d[p] + 1)) - 1) << (16 * p);
    for (int i = 0; i < n; ++i) {
      int v;
      tree >> v;
      domain &= ~bit(v % 4, v / 4);
    }
    domain |= domain << 64;
    tree >> n;
    std::vector<Pair> kids;
    for (int j = 0; j < n; ++j) {
      int u, v = 0;
      tree >> u;
      if (pair)
        tree >> v;
      kids.emplace_back(unpack(u), unpack(v));
    }
    std::vector<Mask> clauses;
    for (size_t i = 0; i < b.size(); ++i)
      for (size_t j = i + 1; j < b.size(); ++j) {
        auto u = bits(b[i]), v = bits(b[j]);
        if (!(u & v))
          clauses.push_back(u | v);
      }
    if (pair) {
      auto count = clauses.size();
      for (size_t j = 0; j < count; ++j)
        clauses.push_back(clauses[j] << 64);
      for (auto r : b) {
        auto z = bits(r);
        clauses.push_back(z | (z << 64));
      }
      for (int p = 0; p < 4; ++p)
        for (int v = 0; v < d[p]; ++v) {
          auto z = slot(p) ^ bit(p, v);
          clauses.push_back(z | (z << 64));
        }
    }
    for (auto [x, y] : kids) {
      Mask u = half ^ bits(x), v = half ^ bits(y);
      clauses.push_back(pair ? u | (v << 64) : u);
      if (pair)
        clauses.push_back(v | (u << 64));
    }
    std::vector<int> proof;
    auto solve = [&](auto &self, Mask dom) -> void {
      Mask bestHits = 0;
      int bestIndex = -1, bestCount = 9;
      for (int i = 0; i < int(clauses.size()); ++i) {
        Mask hits = clauses[i] & dom;
        if (!hits) {
          bestHits = 0;
          bestIndex = i;
          break;
        }
        int count = 0;
        for (int p = 0; p < (pair ? 8 : 4); ++p) {
          if ((hits & slot(p)) == (dom & slot(p))) {
            count = 9;
            break;
          }
          if (hits & slot(p))
            ++count;
        }
        if (count < bestCount) {
          bestHits = hits;
          bestCount = count;
          bestIndex = i;
        }
      }
      if (bestIndex < 0 || bestIndex >= 65536)
        throw std::runtime_error("unrefuted local case");
      proof.push_back(bestIndex);
      for (int p = 0; p < 8; ++p) {
        auto hit = bestHits & slot(p);
        if (!hit)
          continue;
        self(self, (dom & ~slot(p)) | hit);
        dom &= ~hit;
      }
    };
    solve(solve, domain);
    out << std::dec << proof.size() << ' ' << std::hex;
    for (auto i = proof.rbegin(); i != proof.rend(); ++i)
      out << std::setfill('0') << std::setw(4) << *i;
    out << '\n';
    total += proof.size();
    for (auto [x, y] : kids) {
      Board next = b;
      add(next, x);
      if (pair) {
        for (int p = 0; p < 4; ++p)
          if (x[p] == d[p] && y[p] == d[p])
            ++y[p];
        add(next, y);
      }
      visit(next);
    }
  }
};

int main(int argc, char **argv) {
  if (argc != 4)
    return 2;
  std::ifstream seeds(argv[1]), tree(argv[2]);
  std::ofstream out(argv[3]);
  if (!seeds || !tree || !out)
    return 2;
  Builder builder{tree, out};
  std::string line;
  while (std::getline(seeds, line)) {
    std::istringstream in(line);
    Board b(7);
    for (auto &r : b)
      for (auto &x : r)
        if (!(in >> x))
          return 2;
    builder.visit(b);
  }
  std::string extra;
  if (tree >> extra)
    return 2;
  std::cout << "domain_steps=" << builder.total << '\n';
}
