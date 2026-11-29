#pragma once
#include "forcing_records.hpp"
#include <algorithm>
#include <unordered_map>

namespace seed_cascade {
using forcing_records::Board;
using forcing_records::Row;
using Word = std::uint64_t;
using Columns = std::array<unsigned, 6>;
constexpr Row identity{0, 1, 2, 3, 4, 5};

inline Word seedKey(const Columns &columns) {
  // Zero means that column is all distinct. Removing any two zeros gives
  // the same sorted quadruple, even when several part pairs qualify.
  Columns sorted = columns;
  std::sort(sorted.begin(), sorted.end());
  if (sorted[1] != 0)
    throw std::runtime_error("the selected rows have no projected matching");
  Word key = 0;
  for (int p = 2; p < 6; ++p)
    key = (key << 15) | sorted[p];
  return key;
}

struct Catalog {
  std::unordered_map<Word, int> owner;
  std::vector<bool> closed;

  void insert(const Board &board, bool alreadyClosed) {
    const int index = closed.size();
    closed.push_back(alreadyClosed);
    Row perm = identity;
    do {
      Columns columns{};
      int bit = 0;
      for (int j = 1; j < 6; ++j)
        for (int i = 0; i < j; ++i, ++bit)
          for (int p = 0; p < 6; ++p)
            if (board[perm[i]][p] == board[perm[j]][p])
              columns[p] |= 1u << bit;
      auto result = owner.emplace(seedKey(columns), index);
      if (!result.second && result.first->second != index)
        throw std::runtime_error("repeated seed orbit");
    } while (std::next_permutation(perm.begin(), perm.end()));
  }

  bool closedSubset(const Board &board, Row &chosen, int count,
                    int first, Columns columns, unsigned rainbow) const {
    if (count == 6)
      return closed[owner.at(seedKey(columns))];
    // The newest row is already in chosen[0]. All subsets omitting it
    // were checked at the parent with the same set of closed roots.
    const int older = int(board.size()) - 1;
    for (int j = first; j <= older - (6 - count); ++j) {
      Columns next = columns;
      unsigned parts = rainbow;
      for (int p = 0; p < 6; ++p)
        for (int i = 0; i < count; ++i)
          if (board[j][p] == board[chosen[i]][p]) {
            next[p] |= 1u << (count * (count - 1) / 2 + i);
            parts &= ~(1u << p);
          }
      if (__builtin_popcount(parts) < 2)
        continue;
      chosen[count] = j;
      if (closedSubset(board, chosen, count + 1, j + 1, next, parts))
        return true;
    }
    return false;
  }

  bool embedsClosedSeed(const Board &board) const {
    Row chosen{};
    chosen[0] = int(board.size()) - 1;
    return closedSubset(board, chosen, 1, 0, {}, 63);
  }
};

} // namespace seed_cascade
