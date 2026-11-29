// Explore extensions of a fixed seed, normalizing one fresh label per part.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Row = std::array<int, 5>;
using Bits = uint64_t;
using Vertex = std::pair<int, int>;
using Query = std::vector<Vertex>;

struct Search {
  int rank, nu, budget, limit;
  std::vector<Row> rows;
  int expanded = 0;
  uint64_t closed = 0, frontier = 0, candidates = 0;
  bool found = false, force_private = false;
  bool meet(const Row &x, const Row &y) const {
    for (int i = 0; i < rank; ++i)
      if (x[i] == y[i])
        return true;
    return false;
  }
  bool misses(const Query &q, const Row &a) const {
    for (auto [i, v] : q)
      if (a[i] == v)
        return false;
    return true;
  }
  bool matching(Bits mask, int need, const std::vector<Bits> &disjoint) const {
    if (need == 0)
      return true;
    while (std::popcount(mask) >= need) {
      int j = std::countr_zero(mask);
      mask &= mask - 1;
      if (matching(mask & disjoint[j], need - 1, disjoint))
        return true;
    }
    return false;
  }
  bool cover(Bits rest, Query &q,
             const std::array<std::vector<Bits>, 5> &col) const {
    if (!rest)
      return true;
    if (int(q.size()) == budget)
      return false;
    auto a = rows[std::countr_zero(rest)];
    std::vector<int> order;
    for (int i = 0; i < rank; ++i)
      order.push_back(i);
    std::stable_sort(order.begin(), order.end(), [&](int i, int j) {
      return std::popcount(rest & col[i][a[i]]) >
             std::popcount(rest & col[j][a[j]]);
    });
    for (int i : order) {
      q.emplace_back(i, a[i]);
      if (cover(rest & ~col[i][a[i]], q, col))
        return true;
      q.pop_back();
    }
    return false;
  }
  void visit() {
    if (expanded >= limit || rows.size() >= 63) {
      ++frontier;
      return;
    }
    ++expanded;
    Bits all = (Bits(1) << rows.size()) - 1;
    std::vector<Bits> disjoint(rows.size(), all);
    std::array<std::vector<Bits>, 5> col;
    for (int j = 0; j < int(rows.size()); ++j) {
      for (int i = 0; i < rank; ++i) {
        auto &c = col[i];
        c.resize(std::max(int(c.size()), rows[j][i] + 1));
        c[rows[j][i]] |= Bits(1) << j;
      }
    }
    for (int j = 0; j < int(rows.size()); ++j)
      for (int p = 0; p < rank; ++p)
        disjoint[j] &= ~col[p][rows[j][p]];
    if (matching(all, nu + 1, disjoint))
      throw std::logic_error("invalid seed");
    Query q;
    if (!cover(all, q, col)) {
      found = true;
      for (const auto &a : rows) {
        for (int i = 0; i < rank; ++i)
          std::cout << a[i] << ' ';
        std::cout << '\n';
      }
      return;
    }
    // Pad a valid query with often-used vertices in the seed.
    while (int(q.size()) < budget) {
      int best = 0;
      Vertex next;
      for (int i = 0; i < rank; ++i)
        for (int v = 0; v < int(col[i].size()); ++v) {
          Vertex p{i, v};
          int w = std::popcount(col[i][v]);
          if (w > best && std::find(q.begin(), q.end(), p) == q.end()) {
            next = p;
            best = w;
          }
        }
      if (!best)
        break;
      q.push_back(next);
    }
    if (force_private) {
      // Each copy has a cover consisting of its vertices in any one part.
      // Adding all but one vertex of the external edge spends exactly the
      // budget.
      bool selected = false;
      for (int part = 0; part < rank && !selected; ++part)
        for (int keep = 0; keep < rank; ++keep) {
          Query test;
          for (int v = 0; v < (rank - 1) * (nu - 1); ++v)
            test.emplace_back(part, v);
          for (int p = 0; p < rank; ++p)
            if (p != keep)
              test.emplace_back(p, (rank - 1) * (nu - 1));
          if (std::none_of(rows.begin(), rows.end(),
                           [&](const Row &a) { return misses(test, a); })) {
            q = test;
            selected = true;
            break;
          }
        }
    }
    std::vector<Row> kids;
    Row x{};
    auto extend = [&](auto &self, int p, Bits miss) -> void {
      if (p == rank) {
        if (!matching(miss, nu, disjoint))
          kids.push_back(x);
        return;
      }
      for (int v = 0; v <= int(col[p].size()); ++v) {
        if (std::find(q.begin(), q.end(), Vertex{p, v}) != q.end())
          continue;
        x[p] = v;
        self(self, p + 1, v == int(col[p].size()) ? miss : miss & ~col[p][v]);
      }
    };
    extend(extend, 0, all);
    candidates += kids.size();
    if (expanded == 1)
      std::cout << "root_rows=" << rows.size()
                << " root_children=" << kids.size() << '\n';
    if (kids.empty())
      ++closed;
    for (auto child : kids) {
      rows.push_back(child);
      visit();
      rows.pop_back();
      if (found)
        return;
    }
  }
};

int main(int argc, char **argv) {
  if (argc == 4 && std::string(argv[2]) == "projection") {
    const int rank = std::stoi(argv[1]), limit = std::stoi(argv[3]);
    if ((rank != 4 && rank != 5) || limit <= 0)
      return 2;
    int index = 0;
    std::string line;
    while (std::getline(std::cin, line)) {
      std::istringstream input(line);
      Search s{rank, rank == 4 ? 2 : 1, rank == 4 ? 5 : 3, limit, {}};
      for (int j = 0; j < (rank == 4 ? 7 : 5); ++j) {
        Row row{};
        for (int p = 0; p < rank; ++p)
          if (!(input >> row[p]) || row[p] < 0)
            return 2;
        s.rows.push_back(row);
      }
      s.visit();
      std::cout << "seed=" << ++index << " expanded=" << s.expanded
                << " frontier=" << s.frontier << " candidate=" << s.found
                << std::endl;
      if (s.found)
        break;
    }
    return 0;
  }
  if (argc != 5) {
    std::cerr
        << "usage: forcing rank matching|planes|residual|private trim nodes\n";
    return 2;
  }
  int r = std::stoi(argv[1]), k = r == 4 ? 3 : 2, trim = std::stoi(argv[3]),
      limit = std::stoi(argv[4]);
  int q = r - 1;
  if ((r != 4 && r != 5) || trim < 0 || trim >= q * q || limit <= 0)
    return 2;
  Search s{r, k, k * q, limit, {}};
  s.force_private = std::string(argv[2]) == "private";
  for (int c = 0; c < k; ++c) {
    if (std::string(argv[2]) == "matching" ||
        ((std::string(argv[2]) == "residual" || s.force_private) &&
         c == k - 1)) {
      Row a;
      a.fill(std::string(argv[2]) == "matching" ? c : c * q);
      s.rows.push_back(a);
      continue;
    }
    if (std::string(argv[2]) != "planes" &&
        std::string(argv[2]) != "residual" && !s.force_private)
      return 2;
    for (int j = 0; j < q * q - trim; ++j) {
      int x = j / q, y = j % q;
      Row a{};
      a[0] = x + c * q;
      for (int i = 0; i < q; ++i) {
        int z = (i & 1 ? x : 0) ^ (i & 2 ? x << 1 : 0);
        a[i + 1] =
            c * q + (q == 3 ? (i * x + y) % 3 : (z ^ (z & 4 ? 7 : 0) ^ y));
      }
      s.rows.push_back(a);
    }
  }
  auto start = std::chrono::steady_clock::now();
  s.visit();
  std::cout << "expanded=" << s.expanded << " leaves=" << s.closed
            << " frontier=" << s.frontier << " children=" << s.candidates
            << " candidate=" << s.found << " elapsed_ms="
            << std::chrono::duration_cast<std::chrono::milliseconds>(
                   std::chrono::steady_clock::now() - start)
                   .count()
            << '\n';
}
