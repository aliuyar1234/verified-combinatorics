// White7 forcing with two types of witnesses: a row avoiding five vertices,
// or a disjoint pair avoiding two vertices (the remainder needs cover >= 4).
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>

using Row = std::array<int, 4>;
using Mask = uint64_t;
using Board = std::vector<Row>;
struct Option {
  Row row;
  Mask missed;
  bool present;
};
struct Pair {
  int a, b;
};
using Options = std::vector<Option>;
using Query = std::vector<std::pair<int, int>>;

bool disjoint(const Row &a, const Row &b) {
  for (int p = 0; p < 4; ++p)
    if (a[p] == b[p])
      return false;
  return true;
}

struct Tree {
  explicit Tree(int nodeLimit) : limit(nodeLimit) {}
  int limit, nodes = 0, frontier = 0;
  bool found = false;
  int pairBranches = 0, coverBranches = 0;
  Board board;
  std::ostream *output = nullptr;
  void record(bool pair, const Query &q, const std::vector<Pair> &children,
              const Options &pool) {
    if (!output)
      return;
    *output << (pair ? 'P' : 'S') << ' ' << q.size();
    for (auto [p, v] : q)
      *output << ' ' << 4 * v + p;
    *output << ' ' << children.size();
    auto pack = [](Row a) {
      int z = 0;
      for (int p = 0; p < 4; ++p) {
        if (a[p] >= 16)
          throw std::runtime_error("row out of range");
        z |= a[p] << (4 * p);
      }
      return z;
    };
    for (auto [i, j] : children) {
      *output << ' ' << pack(pool[i].row);
      if (pair)
        *output << ' ' << pack(pool[j].row);
    }
    *output << '\n';
  }

  // Cover all one-row extensions except at most 'skip'. A coordinate outside
  // the board is unavailable for the query, as it represents many labels.
  bool cover(const Options &pool, const std::vector<int> &todo,
             const Row &fresh, int left, int skip, Query &query) {
    if (todo.empty())
      return true;
    if (left == 0) {
      return (int)todo.size() <= skip &&
             std::none_of(todo.begin(), todo.end(),
                          [&](int i) { return pool[i].present; });
    }
    int best = todo.front(), weight = 100;
    for (int i : todo) {
      int w = !pool[i].present;
      for (int p = 0; p < 4; ++p)
        w += 2 * (pool[i].row[p] < fresh[p]);
      if (w < weight) {
        best = i;
        weight = w;
      }
    }
    for (int p = 0; p < 4; ++p) {
      int v = pool[best].row[p];
      if (v == fresh[p])
        continue;
      std::vector<int> rest;
      for (int i : todo)
        if (pool[i].row[p] != v)
          rest.push_back(i);
      query.emplace_back(p, v);
      if (cover(pool, rest, fresh, left - 1, skip, query))
        return true;
      query.pop_back();
    }
    if (!skip || pool[best].present)
      return false;
    std::vector<int> rest;
    for (int i : todo)
      if (i != best)
        rest.push_back(i);
    return cover(pool, rest, fresh, left, skip - 1, query);
  }

  void visit() {
    if (nodes >= limit || board.size() >= 63) {
      ++frontier;
      return;
    }
    ++nodes;
    int n = board.size();

    Row fresh{};
    std::vector<Mask> apart(n);
    for (int i = 0; i < n; ++i) {
      for (int p = 0; p < 4; ++p)
        fresh[p] = std::max(fresh[p], board[i][p] + 1);
      for (int j = 0; j < n; ++j)
        if (disjoint(board[i], board[j]))
          apart[i] |= Mask(1) << j;
    }
    Options pool;
    Row x{};
    auto enumerate = [&](auto &self, int p) -> void {
      if (p < 4) {
        for (x[p] = 0; x[p] <= fresh[p]; ++x[p])
          self(self, p + 1);
        return;
      }
      Mask missed = 0;
      for (int j = 0; j < n; ++j)
        if (disjoint(x, board[j])) {
          if (missed & apart[j])
            return;
          missed |= Mask(1) << j;
        }
      pool.push_back(
          {x, missed, std::find(board.begin(), board.end(), x) != board.end()});
    };
    enumerate(enumerate, 0);
    std::vector<int> ids, old;
    for (int i = 0; i < (int)pool.size(); ++i) {
      ids.push_back(i);
      if (pool[i].present)
        old.push_back(i);
    }
    Query q;
    if (!cover(pool, old, fresh, 5, 0, q)) {
      found = true;
      for (auto a : board)
        std::cout << a[0] << ' ' << a[1] << ' ' << a[2] << ' ' << a[3] << '\n';
      return;
    }
    auto misses = [&](int i, const Query &avoid) {
      for (auto [p, v] : avoid)
        if (pool[i].row[p] == v)
          return false;
      return true;
    };
    size_t best = std::count_if(ids.begin(), ids.end(),
                                [&](int i) { return misses(i, q); });
    // Cheap exact narrow branches before considering two-row witnesses.
    for (int skip = 0; skip <= 1 && (size_t)skip < best; ++skip) {
      Query improved;
      if (cover(pool, ids, fresh, 5, skip, improved)) {
        q = improved;
        best = std::count_if(ids.begin(), ids.end(),
                             [&](int i) { return misses(i, q); });
        break;
      }
    }
    if (!best) {
      record(false, q, {}, pool);
      return;
    }
    // Improve the witness query by trying one-vertex replacements and
    // additions. Count missed traces, counting a missed old row as infeasible.
    auto score = [&](const Query &z) {
      size_t count = 0;
      for (int i : ids)
        if (misses(i, z)) {
          if (pool[i].present)
            return ids.size() + 1;
          ++count;
        }
      return count;
    };
    for (;;) {
      size_t previous = best;
      Query next = q;
      for (size_t j = 0; j < q.size() + (q.size() < 5); ++j) {
        Query z = q;
        if (j == q.size())
          z.emplace_back(0, 0);
        for (int p = 0; p < 4; ++p)
          for (int v = 0; v < fresh[p]; ++v) {
            z[j] = {p, v};
            auto weight = score(z);
            if (weight < best) {
              best = weight;
              next = z;
            }
            if (!best) {
              record(false, z, {}, pool);
              return;
            }
          }
      }
      if (previous == best)
        break;
      q = std::move(next);
    }
    std::vector<Pair> branch;
    Query pairQuery;
    if (best > 1) {
      Query vertices;
      for (int p = 0; p < 4; ++p)
        for (int v = 0; v < fresh[p]; ++v)
          vertices.emplace_back(p, v);
      for (size_t u = 0; u < vertices.size(); ++u)
        for (size_t v = 0; v < u; ++v) {
          Query avoid{vertices[u], vertices[v]};
          Mask known = 0;
          bool satisfied = false;
          for (int j = 0; j < n; ++j) {
            bool hit = false;
            for (auto [p, w] : avoid)
              if (board[j][p] == w)
                hit = true;
            if (!hit) {
              if (known & apart[j]) {
                satisfied = true;
                break;
              }
              known |= Mask(1) << j;
            }
          }
          if (satisfied)
            continue;
          std::vector<int> possible;
          for (int i : ids)
            if (misses(i, avoid))
              possible.push_back(i);
          std::vector<Pair> pairs;
          for (size_t ia = 0; ia < possible.size() && pairs.size() < best;
               ++ia) {
            int a = possible[ia];
            for (size_t ib = 0; ib <= ia && pairs.size() < best; ++ib) {
              int b = possible[ib];
              if (pool[a].missed & pool[b].missed)
                continue;
              bool compatible = true;
              for (int p = 0; p < 4; ++p)
                if (pool[a].row[p] == pool[b].row[p] &&
                    pool[a].row[p] != fresh[p])
                  compatible = false;
              if (compatible)
                pairs.push_back({a, b});
            }
          }
          if (pairs.size() < best) {
            pairQuery = avoid;
            branch = std::move(pairs);
            best = branch.size();
            if (!best) {
              record(true, pairQuery, {}, pool);
              return;
            }
          }
        }
    }
    if (!branch.empty()) {
      ++pairBranches;
      record(true, pairQuery, branch, pool);
      for (auto [a, b] : branch) {
        Row y = pool[b].row;
        for (int p = 0; p < 4; ++p)
          if (y[p] == fresh[p] && pool[a].row[p] == fresh[p])
            ++y[p];
        if (!pool[a].present)
          board.push_back(pool[a].row);
        if (!pool[b].present)
          board.push_back(y);
        visit();
        board.resize(n);
        if (found)
          return;
      }
    } else {
      ++coverBranches;
      for (int i : ids)
        if (misses(i, q))
          branch.push_back({i, -1});
      record(false, q, branch, pool);
      for (int i : ids)
        if (misses(i, q)) {
          board.push_back(pool[i].row);
          visit();
          board.pop_back();
          if (found)
            return;
        }
    }
  }
};

int main(int argc, char **argv) {
  if ((argc != 2 && argc != 3) || std::stoi(argv[1]) <= 0)
    return 2;
  std::ofstream proof;
  if (argc == 3) {
    proof.open(argv[2]);
    if (!proof)
      return 2;
  }
  std::string line;
  int index = 0;
  while (std::getline(std::cin, line)) {
    Tree tree{std::stoi(argv[1])};
    if (argc == 3)
      tree.output = &proof;
    std::istringstream input(line);
    for (int j = 0; j < 7; ++j) {
      Row a;
      for (auto &x : a)
        if (!(input >> x) || x < 0 || x > 6)
          return 2;
      tree.board.push_back(a);
    }
    tree.visit();
    std::cout << "seed=" << ++index << " nodes=" << tree.nodes
              << " pair=" << tree.pairBranches
              << " cover=" << tree.coverBranches
              << " frontier=" << tree.frontier << " found=" << tree.found
              << std::endl;
    if (argc == 3 && (tree.frontier || tree.found))
      return 1;
    if (tree.found)
      break;
  }
  if (argc == 3) {
    proof.close();
    if (!proof || index == 0)
      return 2;
  }
  return 0;
}
