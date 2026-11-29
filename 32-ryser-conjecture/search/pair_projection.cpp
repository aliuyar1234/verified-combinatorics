// Count distinct child boards of the two-edge projection moves. The input is
// "cap" followed by six rows. For each deletion budget use the most frequent
// old vertices (breaking ties by vertex number) and test every part subset.
#include "min_queries.hpp"
#include "seed_catalog.hpp"
#include <fstream>
#include <optional>
#include <unordered_set>

// Score the actual children of a query after the two sound one-step tests.
// A partial board's own five-cover is insufficient: the chosen cover must
// also meet every row that could be added to this board.
struct Pruning {
  const Node &seed;
  const seed_cascade::Catalog &catalog;
  std::vector<int> closedSingles;
  std::unordered_map<Mask, bool> closedPairs;

  Pruning(const Node &seed, const seed_cascade::Catalog &catalog)
      : seed(seed), catalog(catalog),
        closedSingles(seed.rows.size() + seed.candidates.size(), -1) {}

  bool closed(const std::vector<Row> &board) const {
    if (catalog.embedsClosedSeed(board))
      return true;
    Node child(board, seed.cap);
    if (child.total > 64)
      throw std::runtime_error("cover mask capacity exceeded");
    Mask cover = 0;
    return child.immediateCover(child.oldMasks(), cover);
  }

  bool single(int i, const Row &row) {
    if (closedSingles[i] == -1) {
      auto board = seed.rows;
      board.push_back(row);
      closedSingles[i] = closed(board);
    }
    return closedSingles[i];
  }

  bool pair(int i, int j, const Row &first, Row second, unsigned unequalFresh,
            unsigned share) {
    if (single(i, first) || single(j, second))
      return true;
    Mask key = ((Mask(i) * closedSingles.size() + j) << 6) | share;
    auto result = closedPairs.find(key);
    if (result != closedPairs.end())
      return result->second;
    for (int p = 0; p < 6; ++p)
      if (unequalFresh & (1u << p))
        ++second[p];
    auto board = seed.rows;
    board.push_back(first);
    board.push_back(second);
    bool answer = closed(board);
    closedPairs.emplace(key, answer);
    return answer;
  }

  void singleScore() {
    Node filtered = seed;
    filtered.candidates.clear();
    for (std::size_t j = 0; j < seed.candidates.size(); ++j) {
      const auto &candidate = seed.candidates[j];
      if (!single(seed.rows.size() + j, candidate.row))
        filtered.candidates.push_back(candidate);
    }
    Queries query(filtered);
    std::cout << "single raw candidates " << seed.candidates.size()
              << ", after pruning " << filtered.candidates.size()
              << ", best query " << query.answer << ", surviving children "
              << query.best << std::endl;
  }
};

struct PairCount {
  std::uint64_t children = 0;
  bool oldWitness = false;
};

PairCount projections(const Node &seed, Mask avoid, unsigned disjoint,
                      Pruning *pruning = nullptr, std::uint64_t limit = UINT64_MAX) {
  std::vector<Row> choices = seed.rows;
  for (const auto &candidate : seed.candidates)
    choices.push_back(candidate.row);
  const auto old = seed.rows.size();
  std::vector<int> allowed;
  for (int i = 0; i < static_cast<int>(choices.size()); i++) {
    bool misses = true;
    for (int p = 0; p < 6; p++) {
      const auto v = choices[i][p];
      if (v < seed.sizes[p] && ((avoid >> (seed.offsets[p] + v)) & 1))
        misses = false;
    }
    if (misses)
      allowed.push_back(i);
  }
  std::vector<bool> singles(choices.size());
  PairCount answer;
  for (size_t a = 0; a < allowed.size(); a++) {
    int i = allowed[a];
    for (size_t b = a; b < allowed.size(); b++) {
      int j = allowed[b];
      unsigned fixed = 0, fresh = 0;
      for (int p = 0; p < 6; p++)
        if (choices[i][p] == choices[j][p]) {
          if (choices[i][p] == seed.sizes[p])
            fresh |= 1u << p;
          else
            fixed |= 1u << p;
        }
      if (fixed & disjoint)
        continue;
      unsigned flexible = fresh & ~disjoint;
      unsigned share = flexible;
      for (;;) {
        auto matches = fixed | share;
        if (matches && __builtin_popcount(matches) <= seed.cap) {
          // The other common fresh symbols denote two distinct new
          // labels in that part. Only equality matters within a part.
          if (static_cast<size_t>(j) < old)
            answer.oldWitness = true;
          else if (static_cast<size_t>(i) < old) {
            if (!pruning || !pruning->single(j, choices[j]))
              singles[j] = true;
          } else if (!pruning || !pruning->pair(i, j, choices[i], choices[j],
                                                fresh & ~share, share)) {
            if (++answer.children >= limit)
              return answer;
          }
        }
        if (!share)
          break;
        share = (share - 1) & flexible;
      }
    }
  }
  answer.children +=
      std::count(singles.begin(), singles.end(), true) + answer.oldWitness;
  return answer;
}

int main(int argc, char **argv) {
  if (argc > 2)
    return 2;
  std::optional<seed_cascade::Catalog> catalog;
  if (argc == 2) {
    std::ifstream records(argv[1]);
    int n;
    if (!records || !(std::cin >> n) || n < 1)
      return 2;
    std::unordered_set<std::string> open;
    for (int j = 0; j < n; ++j) {
      std::string header;
      if (!(std::cin >> header) || !open.insert(header).second)
        return 2;
    }
    catalog.emplace();
    catalog->owner.reserve(2022120);
    std::string header, rest;
    while (records >> header) {
      catalog->insert(forcing_records::seed(header), !open.erase(header));
      std::getline(records, rest);
    }
    if (!open.empty() || catalog->closed.size() != 5919 || catalog->owner.size() != 2022120)
      throw std::runtime_error("incomplete seed catalog");
  }
  int cap;
  while (std::cin >> cap) {
    if (cap < 1 || cap > 4)
      return 2;
    std::vector<Row> rows(6);
    for (auto &x : rows)
      for (int &v : x) {
        if (!(std::cin >> v) || v < 0 || v > 5)
          return 2;
      }
    Node seed(rows, cap);
    std::optional<Pruning> pruning;
    if (catalog) {
      pruning.emplace(seed, *catalog);
      pruning->singleScore();
    }
    std::vector<int> frequency(seed.total), order(seed.total);
    for (auto &x : rows)
      for (int p = 0; p < 6; p++)
        frequency[seed.offsets[p] + x[p]]++;
    std::iota(order.begin(), order.end(), 0);
    std::stable_sort(order.begin(), order.end(),
                     [&](int a, int b) { return frequency[a] > frequency[b]; });
    Mask avoid = 0;
    for (int r = 5; r >= 2; r--) {
      avoid |= Mask(1) << order[5 - r];
      std::uint64_t best = UINT64_MAX;
      unsigned bestParts = 0;
      bool vacuous = false;
      for (unsigned p = 1; p < 64; p++)
        if (__builtin_popcount(p) == r) {
          auto n = projections(seed, avoid, p);
          if (n.children < best) {
            best = n.children;
            bestParts = p;
            vacuous = n.oldWitness;
          }
        }
      std::cout << "rank " << r << " avoid " << avoid << " parts " << bestParts
                << " distinct_children " << best << " old_pair " << vacuous;
      if (pruning) {
        auto result = projections(seed, avoid, bestParts, &*pruning);
        std::cout << " after_pruning " << result.children;
        auto minimum = result.children;
        unsigned minParts = bestParts;
        for (unsigned p = 1; p < 64 && minimum; ++p) {
          if (p == bestParts || __builtin_popcount(p) != r)
            continue;
          auto other = projections(seed, avoid, p, &*pruning, minimum);
          if (other.children < minimum) {
            minimum = other.children;
            minParts = p;
          }
        }
        std::cout << " best_pruned_parts " << minParts
                  << " minimum_after_pruning " << minimum;
      }
      std::cout << std::endl;
    }
  }
}
