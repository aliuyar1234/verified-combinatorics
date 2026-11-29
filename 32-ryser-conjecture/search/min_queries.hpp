#pragma once
#include "forcing_node.hpp"
#include <numeric>

// Choose at most five old vertices that cover every old row. Minimize the
// exact number of candidate rows that avoid them. The caller may supply a
// candidate list already filtered by sound lookahead rules.
struct Queries {
  const Node &node;
  int best;
  Mask answer = 0;
  std::vector<int> order;
  std::vector<Mask> oldHits;
  std::vector<std::vector<Mask>> avoids, survivors;

  explicit Queries(const Node &input)
      : node(input), best(int(input.candidates.size()) + 1), order(input.total),
        oldHits(input.total), avoids(input.total), survivors(6) {
    const int words = (input.candidates.size() + 63) / 64;
    for (auto &bits : avoids)
      bits.assign(words, 0);
    for (auto &bits : survivors)
      bits.assign(words, 0);

    std::vector<int> remaining(input.total);
    for (std::size_t j = 0; j < input.candidates.size(); ++j) {
      const Mask bit = Mask(1) << (j % 64);
      survivors[0][j / 64] |= bit;
      for (int v = 0; v < input.total; ++v)
        if (!(input.candidates[j].vertices & (Mask(1) << v))) {
          avoids[v][j / 64] |= bit;
          ++remaining[v];
        }
    }
    for (std::size_t j = 0; j < input.rows.size(); ++j)
      for (int p = 0; p < 6; ++p)
        oldHits[input.offsets[p] + input.rows[j][p]] |= Mask(1) << j;

    std::iota(order.begin(), order.end(), 0);
    std::stable_sort(order.begin(), order.end(),
                     [&](int a, int b) { return remaining[a] < remaining[b]; });
    visit(0, 0, 0, 0);
  }

  void visit(int depth, int first, Mask chosen, Mask covered) {
    const int last = int(order.size()) - (5 - depth);
    for (int i = first; i <= last && best > 0; ++i) {
      const int v = order[i];
      const Mask hits = covered | oldHits[v];
      if (depth == 4 && hits != node.allRows)
        continue;

      int count = 0;
      auto &next = survivors[depth + 1];
      for (std::size_t w = 0; w < next.size(); ++w) {
        next[w] = survivors[depth][w] & avoids[v][w];
        count += __builtin_popcountll(next[w]);
        // A bound at the final vertex suffices. At internal nodes the
        // next recursion level needs every word of the survivor mask.
        if (depth == 4 && count >= best)
          break;
      }
      const Mask query = chosen | (Mask(1) << v);
      if (hits == node.allRows && count < best) {
        answer = query;
        best = count;
      }
      if (depth < 4 && best > 0)
        visit(depth + 1, i + 1, query, hits);
    }
  }
};
