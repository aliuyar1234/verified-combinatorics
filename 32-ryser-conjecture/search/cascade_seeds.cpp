// Replay the independently checked postorder forest with cross-root pruning.
// Each newly excluded catalog entry is immediately available to later roots.
#include "seed_catalog.hpp"
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <unordered_set>

using seed_cascade::Board;
using seed_cascade::Row;
using seed_cascade::Catalog;

struct Node {
  Row incoming;
  int firstChild = -1;
  int nextSibling = -1;
};

struct Root {
  int id;
  Board seed;
  std::vector<Node> nodes;

  void read(std::istream &input) {
    std::vector<int> stack;
    std::string instruction;
    while (input >> instruction) {
      auto h = forcing_records::header(instruction);
      if (h.children > stack.size())
        throw std::runtime_error("postorder underflow");
      Node node{h.incoming};
      for (std::size_t i = 0; i < h.children; ++i) {
        int child = stack.back();
        stack.pop_back();
        nodes[child].nextSibling = node.firstChild;
        node.firstChild = child;
      }
      stack.push_back(nodes.size());
      nodes.push_back(node);
    }
    if (stack.size() != 1)
      throw std::runtime_error("expected one root");
  }

  bool replay(const Catalog &catalog, int index, Board &board, int budget,
              int &queries, int &references) const {
    if (board.size() > 6 && catalog.embedsClosedSeed(board)) {
      ++references;
      return true;
    }
    if (queries == budget)
      return false;
    ++queries;
    for (int j = nodes[index].firstChild; j >= 0; j = nodes[j].nextSibling) {
      board.push_back(nodes[j].incoming);
      bool ok = replay(catalog, j, board, budget, queries, references);
      board.pop_back();
      if (!ok)
        return false;
    }
    return true;
  }
};

int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  std::unordered_set<std::string> pending;
  for (std::string s; std::cin >> s;)
    if (!pending.insert(s).second)
      throw std::runtime_error("duplicate seed in input");
  const auto requested = pending.size();
  std::ifstream records(argv[1]);
  if (!records || !requested)
    return 2;
  Catalog catalog;
  catalog.owner.reserve(2022120);
  std::vector<Root> roots;
  for (std::string line; std::getline(records, line);) {
    std::istringstream input(line);
    std::string header;
    input >> header;
    auto board = forcing_records::seed(header);
    const bool known = !pending.erase(header);
    int id = catalog.closed.size();
    catalog.insert(board, known);
    if (!known) {
      roots.push_back({id, std::move(board), {}});
      roots.back().read(input);
    }
  }
  if (!pending.empty() || catalog.closed.size() != 5919 || catalog.owner.size() != 2022120)
    throw std::runtime_error("input does not cover the unrestricted catalog");
  std::cout << "initially closed " << catalog.closed.size() - requested
            << ", pending " << requested << '\n';
  std::size_t remaining = requested;
  for (int budget = 1; remaining; budget *= 2) {
    for (int pass = 1;; ++pass) {
      int added = 0, queriesUsed = 0, referencesUsed = 0;
      for (const auto &root : roots) {
        if (catalog.closed[root.id])
          continue;
        int queries = 0, references = 0;
        Board board = root.seed;
        if (root.replay(catalog, int(root.nodes.size()) - 1, board, budget, queries, references)) {
          catalog.closed[root.id] = true;
          ++added;
          queriesUsed += queries;
          referencesUsed += references;
        }
      }
      remaining -= added;
      std::cout << "budget " << budget << ", pass " << pass << ", added " << added
                << ", remaining " << remaining << ", queries " << queriesUsed
                << ", references " << referencesUsed << std::endl;
      if (!remaining || !added)
        break;
    }
    if (budget > std::numeric_limits<int>::max() / 2)
      throw std::runtime_error("exhausted query budgets");
  }
  return 0;
}
