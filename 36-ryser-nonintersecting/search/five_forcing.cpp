// Search matching-two extensions without an eight-cover. A trace uses the
// labels on the board and one wildcard (an arbitrary unseen label) per part.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Row = std::array<int, 5>;
using Board = std::vector<Row>;
using Word = std::uint64_t;
using Bits = std::vector<Word>;
using Query = std::vector<int>;

bool apart(const Row &a, const Row &b) {
  for (int p = 0; p < 5; ++p)
    if (a[p] == b[p])
      return false;
  return true;
}
int size(const Bits &b) {
  int n = 0;
  for (Word word : b)
    n += std::popcount(word);
  return n;
}
int first(const Bits &b) {
  for (size_t j = 0; j < b.size(); ++j)
    if (b[j])
      return 64 * j + std::countr_zero(b[j]);
  return -1;
}
void subtract(Bits &a, const Bits &b) {
  for (size_t j = 0; j < a.size(); ++j)
    a[j] &= ~b[j];
}
void intersect(Bits &a, const Bits &b) {
  for (size_t j = 0; j < a.size(); ++j)
    a[j] &= b[j];
}
void set(Bits &b, int i) { b[i / 64] |= Word(1) << (i % 64); }
void erase(Bits &b, int i) { b[i / 64] &= ~(Word(1) << (i % 64)); }
std::vector<int> indices(const Bits &b) {
  std::vector<int> ids;
  for (size_t j = 0; j < b.size(); ++j)
    for (Word w = b[j]; w; w &= w - 1)
      ids.push_back(64 * j + std::countr_zero(w));
  return ids;
}

struct Domain {
  const Board &board;
  Row fresh{}, offset{};
  Board traces;
  std::vector<Word> missed;
  std::vector<int> old;
  Bits live, present;
  std::vector<Bits> column, hits;
  std::array<Bits, 5> wildcard;

  explicit Domain(const Board &b, int exactAnchor) : board(b) {
    std::vector<Word> conflicts(board.size());
    for (int j = 0; j < int(board.size()); ++j) {
      for (int p = 0; p < 5; ++p)
        fresh[p] = std::max(fresh[p], b[j][p] + 1);
      for (int k = 0; k < j; ++k)
        if (apart(b[j], b[k]))
          conflicts[j] |= Word(1) << k;
    }
    for (int p = 1; p < 5; ++p)
      offset[p] = offset[p - 1] + fresh[p - 1];
    Row x{};
    auto generate = [&](auto &self, int p) -> void {
      if (p < 5) {
        for (x[p] = 0; x[p] <= fresh[p]; ++x[p])
          self(self, p + 1);
        return;
      }
      // In exact-residual mode, only the supplied rows preceding the
      // anchor may be disjoint from it. All other modes allow extensions.
      if (exactAnchor >= 0 && apart(x, b[exactAnchor]) &&
          std::find(b.begin(), b.begin() + exactAnchor, x) ==
              b.begin() + exactAnchor)
        return;
      Word m = 0;
      for (int j = 0; j < int(board.size()); ++j)
        if (apart(x, b[j])) {
          if (m & conflicts[j])
            return;
          m |= Word(1) << j;
        }
      traces.push_back(x);
      missed.push_back(m);
    };
    generate(generate, 0);
    int words = (traces.size() + 63) / 64;
    live.resize(words);
    present.resize(words);
    hits.assign(board.size(), Bits(words));
    column.assign(offset[4] + fresh[4], Bits(words));
    for (auto &c : wildcard)
      c.resize(words);
    for (int i = 0; i < int(traces.size()); ++i) {
      set(live, i);
      for (int p = 0; p < 5; ++p)
        if (traces[i][p] < fresh[p])
          set(column[offset[p] + traces[i][p]], i);
        else
          set(wildcard[p], i);
      for (int j = 0; j < int(board.size()); ++j)
        if (!(missed[i] >> j & 1))
          set(hits[j], i);
    }
    for (const Row &a : board) {
      int i =
          std::lower_bound(traces.begin(), traces.end(), a) - traces.begin();
      if (i == int(traces.size()) || traces[i] != a)
        throw std::logic_error("seed has three disjoint rows");
      old.push_back(i);
      set(present, i);
    }
  }

  // A disjoint witness y must also meet every board row missed by x. Two
  // wildcards in one part may name different unseen labels.
  Bits neighbors(int i) const {
    Bits b = live;
    for (Word m = missed[i]; m; m &= m - 1)
      intersect(b, hits[std::countr_zero(m)]);
    for (int p = 0; p < 5; ++p)
      if (traces[i][p] < fresh[p])
        subtract(b, column[offset[p] + traces[i][p]]);
    return b;
  }

  bool cover(const Bits &b, int budget, Query &q) const {
    int i = first(b);
    if (i < 0)
      return true;
    if (!budget)
      return false;
    for (int p = 0; p < 5; ++p)
      if (traces[i][p] < fresh[p]) {
        int v = offset[p] + traces[i][p];
        Bits rest = b;
        subtract(rest, column[v]);
        q.push_back(v);
        if (cover(rest, budget - 1, q))
          return true;
        q.pop_back();
      }
    return false;
  }

  // Each deletion is necessary: if x belonged to a counterexample, D(x)
  // would have no three-cover. Deletions are unconditional for this board.
  bool prune(long long &removed) {
    for (;;) {
      int count = 0;
      for (int i : indices(live)) {
        Bits residual = neighbors(i);
        Query q;
        if (!cover(residual, 3, q))
          continue;
        if (present[i / 64] >> (i % 64) & 1)
          return false;
        erase(live, i);
        ++count;
        ++removed;
      }
      // If an existing x misses a prospective y, every row of D(x) must
      // meet y. Remove y when this leaves a three-cover of all of D(x).
      for (int anchor : old) {
        Bits residual = neighbors(anchor);
        for (int i : indices(residual)) {
          if (present[i / 64] >> (i % 64) & 1)
            continue;
          Bits allowed(residual.size());
          for (int p = 0; p < 5; ++p) {
            const Bits &c = traces[i][p] == fresh[p]
                                ? wildcard[p]
                                : column[offset[p] + traces[i][p]];
            for (size_t j = 0; j < c.size(); ++j)
              allowed[j] |= c[j];
          }
          intersect(allowed, residual);
          Query q;
          if (cover(allowed, 3, q)) {
            erase(live, i);
            erase(residual, i);
            ++count;
            ++removed;
          }
        }
        Query q;
        if (cover(residual, 3, q))
          return false;
      }
      if (!count)
        return true;
    }
  }

  // Choose a query hitting the known witnesses, then reduce the number of
  // remaining traces by adding high-frequency vertices.
  bool query(Bits b, int budget, Bits &rest) const {
    Bits known = b;
    intersect(known, present);
    Query q;
    if (!cover(known, budget, q))
      return false;
    auto improve = [&](Query vertices) {
      Bits remaining = b;
      for (int v : vertices)
        subtract(remaining, column[v]);
      while (int(vertices.size()) < budget) {
        int best = 0, arg = -1;
        for (int v = 0; v < int(column.size()); ++v) {
          int score = 0;
          for (size_t w = 0; w < remaining.size(); ++w)
            score += std::popcount(remaining[w] & column[v][w]);
          if (score > best) {
            best = score;
            arg = v;
          }
        }
        if (!best)
          break;
        vertices.push_back(arg);
        subtract(remaining, column[arg]);
      }
      if (rest.empty() || size(remaining) < size(rest))
        rest = std::move(remaining);
    };
    improve(q);
    for (int p = 0; p < 5; ++p) {
      Query part;
      for (int v = offset[p]; v < offset[p] + fresh[p]; ++v) {
        Bits hit = known;
        intersect(hit, column[v]);
        if (first(hit) >= 0)
          part.push_back(v);
      }
      if (int(part.size()) <= budget)
        improve(part);
    }
    return true;
  }
};

struct Search {
  int limit, nodes = 0, leaves = 0, frontier = 0, singles = 0, residuals = 0,
             pairs = 0;
  int rootWidth = 0, exactAnchor = -1;
  bool privateQueries = false;
  long long removed = 0;
  void visit(Board &board) {
    if (nodes >= limit || board.size() >= 63) {
      ++frontier;
      return;
    }
    ++nodes;
    Domain d(board, exactAnchor);
    if (!d.prune(removed)) {
      ++leaves;
      return;
    }
    Bits rest;
    if (!d.query(d.live, 8, rest)) {
      std::cerr << "board without eight-cover\n";
      for (auto x : board) {
        for (int v : x)
          std::cerr << v << ' ';
        std::cerr << '\n';
      }
      throw std::runtime_error("candidate requires independent verification");
    }
    int best = size(rest), rule = 0;
    // For the private-witness search also allow the omitted parts on
    // the two anchors to differ. A new bridge may then meet both anchors.
    if (privateQueries) {
      for (int i = 0; i < int(board.size()); ++i)
        for (int j = 0; j < i; ++j) {
          if (!apart(board[i], board[j]))
            continue;
          for (int p = 0; p < 5; ++p)
            for (int q = 0; q < 5; ++q) {
              Bits candidates = d.live;
              for (int k = 0; k < 5; ++k) {
                if (k != p)
                  subtract(candidates, d.column[d.offset[k] + board[i][k]]);
                if (k != q)
                  subtract(candidates, d.column[d.offset[k] + board[j][k]]);
              }
              int width = size(candidates);
              if (width >= best)
                continue;
              Bits old = candidates;
              intersect(old, d.present);
              if (first(old) < 0) {
                rest = std::move(candidates);
                best = width;
              }
            }
        }
    }
    for (int i : d.old) {
      Bits candidates;
      if (d.query(d.neighbors(i), 3, candidates) && size(candidates) < best) {
        best = size(candidates);
        rest = std::move(candidates);
        rule = 1;
      }
    }
    std::vector<std::pair<int, int>> winning;
    // Try four-vertex queries in a single part and four-subsets of old rows.
    // The query choice is heuristic. Every witness to the chosen query is
    // enumerated, including pairs that each use fresh labels in the same part.
    auto tryPair = [&](const Query &q) {
      if (!best)
        return;
      Bits allowed = d.live;
      for (int v : q)
        subtract(allowed, d.column[v]);
      Bits known = allowed;
      intersect(known, d.present);
      auto ids = indices(known);
      for (int i : ids)
        for (int j : ids)
          if (i < j && apart(d.traces[i], d.traces[j]))
            return;
      std::vector<std::pair<int, int>> witnesses;
      for (int i : indices(allowed)) {
        Bits other = d.neighbors(i);
        intersect(other, allowed);
        for (size_t w = i / 64; w < other.size(); ++w) {
          Word mask = other[w];
          if (w == size_t(i / 64))
            mask &= ~Word(0) << (i % 64);
          for (; mask; mask &= mask - 1) {
            witnesses.emplace_back(i, 64 * w + std::countr_zero(mask));
            if (int(witnesses.size()) >= best)
              return;
          }
        }
      }
      best = witnesses.size();
      winning = std::move(witnesses);
      rule = 2;
    };
    for (int p = 0; p < 5 && best; ++p) {
      const int n = d.fresh[p];
      Query q;
      auto subsets = [&](auto &self, int v, int need) -> void {
        if (!need) {
          tryPair(q);
          return;
        }
        for (; v + need <= n && best; ++v) {
          q.push_back(d.offset[p] + v);
          self(self, v + 1, need - 1);
          q.pop_back();
        }
      };
      subsets(subsets, 0, std::min(4, n));
    }
    for (auto a : board)
      for (int skip = 0; skip < 5 && best; ++skip) {
        Query q;
        for (int p = 0; p < 5; ++p)
          if (p != skip)
            q.push_back(d.offset[p] + a[p]);
        tryPair(q);
      }
    if (nodes == 1)
      rootWidth = best;
    if (!best) {
      ++leaves;
      return;
    }
    auto n = board.size();
    if (rule == 2) {
      ++pairs;
      for (auto [i, j] : winning) {
        auto b = d.traces[j];
        for (int p = 0; p < 5; ++p)
          if (b[p] == d.fresh[p] && d.traces[i][p] == d.fresh[p])
            ++b[p];
        if (!(d.present[i / 64] >> (i % 64) & 1))
          board.push_back(d.traces[i]);
        if (!(d.present[j / 64] >> (j % 64) & 1))
          board.push_back(b);
        visit(board);
        board.resize(n);
      }
    } else {
      if (rule)
        ++residuals;
      else
        ++singles;
      for (int i : indices(rest)) {
        board.push_back(d.traces[i]);
        visit(board);
        board.resize(n);
      }
    }
  }
};

Board example() {
  return {{0, 0, 0, 2, 0}, {1, 1, 1, 2, 0}, {2, 2, 2, 0, 0}, {3, 3, 2, 1, 0},
          {4, 4, 2, 2, 1}, {0, 2, 1, 1, 1}, {2, 3, 1, 2, 2}, {0, 1, 2, 0, 2},
          {1, 3, 0, 0, 1}, {0, 4, 1, 0, 0}, {0, 3, 2, 2, 3}, {0, 3, 2, 3, 0},
          {0, 3, 3, 2, 0}, {5, 5, 4, 4, 4}};
}

using Part = std::array<int, 4>;
Part normalize(const Part &a) {
  Part map{-1, -1, -1, -1}, out{};
  int next = 0;
  for (int i = 0; i < 4; ++i) {
    if (map[a[i]] < 0)
      map[a[i]] = next++;
    out[i] = map[a[i]];
  }
  return out;
}
std::set<Part> fourPartitions() {
  std::set<Part> partitions;
  for (int x = 0; x < 256; ++x)
    partitions.insert(
        normalize({x & 3, (x >> 2) & 3, (x >> 4) & 3, (x >> 6) & 3}));
  return partitions;
}

// Four residual rows have distinct first and second labels. Quotient their
// last three coordinate partitions by row permutations and tail-part swaps.
std::vector<Board> projected() {
  using Tail = std::array<Part, 3>;
  auto partitions = fourPartitions();
  std::set<Tail> tails;
  for (auto a : partitions)
    for (auto b : partitions)
      for (auto c : partitions) {
        if (b < a || c < b)
          continue;
        bool ok = true;
        for (int i = 0; i < 4; ++i)
          for (int j = 0; j < i; ++j)
            if (a[i] != a[j] && b[i] != b[j] && c[i] != c[j])
              ok = false;
        if (!ok)
          continue;
        Tail t{a, b, c}, best = t;
        Part perm{0, 1, 2, 3};
        do {
          Tail s{};
          for (int p = 0; p < 3; ++p) {
            for (int j = 0; j < 4; ++j)
              s[p][j] = t[p][perm[j]];
            s[p] = normalize(s[p]);
          }
          std::sort(s.begin(), s.end());
          best = std::min(best, s);
        } while (std::next_permutation(perm.begin(), perm.end()));
        tails.insert(best);
      }
  std::vector<Board> result;
  for (auto t : tails) {
    Board b;
    for (int j = 0; j < 4; ++j)
      b.push_back({j, j, t[0][j], t[1][j], t[2][j]});
    Row e{4, 4};
    for (int p = 0; p < 3; ++p)
      e[p + 2] = *std::max_element(t[p].begin(), t[p].end()) + 1;
    b.push_back(e);
    result.push_back(std::move(b));
  }
  return result;
}

// The eight vertices of an old disjoint pair outside part p force a row
// meeting the pair in part p alone. Canonicalize the five new rows by the
// anchor they meet and by simultaneous permutations of rows and parts.
std::vector<Board> privateSeeds(int samplePerClass) {
  const auto partSet = fourPartitions();
  const std::vector<Part> parts(partSet.begin(), partSet.end());
  constexpr int codes = 15 * 15 * 15 * 15 * 15;
  std::vector<Board> boards;
  for (int minority = 0; minority <= 2; ++minority) {
    Row perm{0, 1, 2, 3, 4};
    struct Action {
      Row order;
      std::array<std::array<int, 15>, 5> newColumn;
    };
    std::vector<Action> actions;
    do {
      bool preserves = true;
      for (int p = 0; p < 5; ++p)
        if ((p < minority) != (perm[p] < minority))
          preserves = false;
      if (!preserves)
        continue;
      Action action{perm, {}};
      for (int p = 0; p < 5; ++p)
        for (int c = 0; c < 15; ++c) {
          Part col{};
          int j = 0;
          for (int v = 0; v < 5; ++v)
            if (v != p) {
              int w = perm[v];
              col[j++] = parts[c][w - (w > perm[p])];
            }
          auto clean = normalize(col);
          action.newColumn[p][c] =
              std::lower_bound(parts.begin(), parts.end(), clean) -
              parts.begin();
        }
      actions.push_back(action);
    } while (std::next_permutation(perm.begin(), perm.end()));
    std::array<std::array<int, 15>, 5> hits{};
    int required = 0;
    for (int i = 0; i < 5; ++i)
      for (int j = 0; j < i; ++j) {
        int bit = 1 << (i * (i - 1) / 2 + j);
        if ((i < minority) == (j < minority))
          required |= bit;
        for (int p = 0; p < 5; ++p)
          if (i != p && j != p)
            for (int c = 0; c < 15; ++c)
              if (parts[c][i - (i > p)] == parts[c][j - (j > p)])
                hits[p][c] |= bit;
      }
    std::vector<bool> seen(codes);
    std::vector<Row> reps;
    int admissible = 0;
    for (int key = 0; key < codes; ++key) {
      Row c;
      int value = key, mask = 0;
      for (int p = 0; p < 5; ++p) {
        c[p] = value % 15;
        value /= 15;
        mask |= hits[p][c[p]];
      }
      if ((mask & required) != required)
        continue;
      ++admissible;
      if (seen[key])
        continue;
      reps.push_back(c);
      for (const auto &a : actions) {
        int image = 0;
        for (int p = 4; p >= 0; --p)
          image = 15 * image + a.newColumn[p][c[a.order[p]]];
        seen[image] = true;
      }
    }
    int take = samplePerClass < 0 ? int(reps.size())
                                  : std::min(samplePerClass, int(reps.size()));
    std::cout << "minority=" << minority << " admissible=" << admissible
              << " orbits=" << reps.size() << " sampled=" << take << '\n';
    for (int t = 0; t < take; ++t) {
      Row c = reps[size_t(t) * reps.size() / take];
      Board b{{0, 0, 0, 0, 0}, {1, 1, 1, 1, 1}};
      for (int i = 0; i < 5; ++i) {
        Row x;
        for (int p = 0; p < 5; ++p)
          x[p] = i == p ? (i < minority) : 2 + parts[c[p]][i - (i > p)];
        b.push_back(x);
      }
      boards.push_back(b);
    }
  }
  return boards;
}

int main(int argc, char **argv) {
  if (argc == 2 && std::string(argv[1]) == "private-covers") {
    std::array<int, 3> counts{}, excluded{};
    for (const Board &b : privateSeeds(-1)) {
      int minority = 0;
      for (int p = 0; p < 5; ++p)
        minority += b[p + 2][p];
      ++counts[minority];
      Domain d(b, -1);
      for (int i : d.old) {
        Query q;
        if (d.cover(d.neighbors(i), 3, q)) {
          ++excluded[minority];
          break;
        }
      }
    }
    for (int i = 0; i < 3; ++i)
      std::cout << "minority=" << i << " direct_residual_covers=" << excluded[i]
                << " total=" << counts[i] << '\n';
    return 0;
  }
  if ((argc != 3 && argc != 4) || std::stoi(argv[2]) <= 0) {
    std::cerr << "usage: five_forcing "
                 "matching|example|example-exact|projected|private "
                 "NODES_PER_SEED [PRIVATE_SAMPLE_PER_CLASS]\n       "
                 "five_forcing private-covers\n";
    return 2;
  }
  std::string mode = argv[1];
  int limit = std::stoi(argv[2]);
  std::vector<Board> seeds;
  if (argc == 4 && (mode != "private" || std::stoi(argv[3]) < 0))
    return 2;
  if (mode == "private")
    seeds = privateSeeds(argc == 4 ? std::stoi(argv[3]) : -1);
  else if (mode == "matching")
    seeds = {{{0, 0, 0, 0, 0}, {1, 1, 1, 1, 1}}};
  else if (mode == "example" || mode == "example-exact")
    seeds = {example()};
  else if (mode == "projected")
    seeds = projected();
  else
    return 2;
  std::cout << "seeds=" << seeds.size() << '\n';
  int index = 0, closed = 0;
  for (auto b : seeds) {
    Search s{limit};
    s.privateQueries = mode == "private";
    if (mode == "example-exact")
      s.exactAnchor = b.size() - 1;
    s.visit(b);
    closed += !s.frontier;
    std::cout << "seed=" << ++index << " nodes=" << s.nodes
              << " root_width=" << s.rootWidth << " leaves=" << s.leaves
              << " frontier=" << s.frontier << " single=" << s.singles
              << " residual=" << s.residuals << " pair=" << s.pairs
              << " pruned=" << s.removed << std::endl;
  }
  std::cout << "closed_seeds=" << closed << '/' << seeds.size() << '\n';
  return 0;
}
