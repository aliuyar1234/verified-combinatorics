// Generate a small finite-domain refutation for each forcing query.
// Each part occupies sixteen bits in a 96-bit domain. A clause names a set
// of vertices of which an admissible witness must use at least one.
#include "forcing_records.hpp"
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using forcing_records::Board;
using forcing_records::Row;
using Mask = unsigned __int128;
constexpr Mask partMask = 65535;
constexpr char digits[] = "0123456789abcdef";

Mask vertex(int part, int label) { return Mask(1) << (16 * part + label); }

Mask rowMask(const Row &row) {
  Mask mask = 0;
  for (int p = 0; p < 6; p++)
    mask |= vertex(p, row[p]);
  return mask;
}

struct Node {
  forcing_records::Header record;
  std::vector<int> children;
};

struct Generator {
  std::ostream &output;
  std::size_t steps = 0, nodes = 0, maximum = 0;

  // A witness must hit the chosen clause. Split by its first hitting part.
  // A part already contained in the clause satisfies it unconditionally.
  void refute(Mask domain, const std::vector<Mask> &clauses,
              std::vector<unsigned char> &program) {
    ++steps;
    int fewest = 7, index = -1;
    Mask selected = 0;
    for (std::size_t j = 0; j < clauses.size(); j++) {
      Mask possible = domain & clauses[j];
      if (!possible) {
        index = j;
        selected = 0;
        break;
      }
      int count = 0;
      for (int p = 0; p < 6; p++) {
        Mask part = partMask << (16 * p);
        if ((domain & part) == (possible & part)) {
          count = 7;
          break;
        }
        if (possible & part)
          ++count;
      }
      if (count < fewest) {
        fewest = count;
        index = j;
        selected = possible;
      }
    }
    if (index < 0 || index >= 256)
      throw std::runtime_error("no refuting clause");
    program.push_back(static_cast<unsigned char>(index));
    for (int p = 0; p < 6; p++) {
      Mask part = partMask << (16 * p), hit = selected & part;
      if (!hit)
        continue;
      refute((domain & ~part) | hit, clauses, program);
      domain &= ~hit;
    }
  }

  void visit(const std::vector<Node> &tree, int index, Board &rows) {
    const auto &node = tree[index];
    ++nodes;
    Mask forbidden = 0, domain = 0;
    auto query = node.record.query;
    for (int j = 0; j < 5; j++) {
      int symbol = (query >> (7 * j)) & 127;
      forbidden |= vertex(symbol % 8, symbol / 8);
    }
    for (int p = 0; p < 6; p++) {
      int choices = 1;
      for (const Row &r : rows)
        choices = std::max(choices, r[p] + 2);
      if (choices > 16)
        throw std::runtime_error("domain exceeds sixteen labels");
      domain |= ((Mask(1) << choices) - 1) << (16 * p);
    }
    domain &= ~forbidden;
    std::vector<Mask> clauses;
    for (const Row &r : rows) {
      Mask mask = rowMask(r);
      clauses.push_back(mask);
      // Distinct rows differ in at least two parts. Ignore one known
      // mismatch and require a mismatch elsewhere.
      bool covered = false;
      for (int j = 0; j < 5; j++) {
        int symbol = (query >> (7 * j)) & 127, p = symbol % 8;
        if (r[p] != symbol / 8)
          continue;
        clauses.push_back(~mask & ~(partMask << (p * 16)));
        covered = true;
        break;
      }
      if (!covered)
        throw std::runtime_error("query misses old row");
    }
    for (int child : node.children)
      clauses.push_back(~rowMask(tree[child].record.incoming));
    std::vector<unsigned char> proof;
    refute(domain, clauses, proof);
    maximum = std::max(maximum, proof.size());
    for (int child : node.children) {
      rows.insert(rows.begin(), tree[child].record.incoming);
      visit(tree, child, rows);
      rows.erase(rows.begin());
    }
    int incoming = 0;
    for (int p = 0; p < 6; p++)
      incoming |= node.record.incoming[p] << (4 * p);
    output << ' ' << std::hex << incoming << ',' << query << ','
           << node.children.size() << ',' << proof.size() << ',';
    for (auto i = proof.rbegin(); i != proof.rend(); i++)
      output << digits[*i >> 4] << digits[*i & 15];
  }
};

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  std::ifstream input(argv[1]);
  std::ofstream output(argv[2]);
  if (!input || !output)
    return 2;
  Generator generator{output};
  std::string line;
  while (std::getline(input, line)) {
    std::istringstream stream(line);
    std::string head, token;
    stream >> head;
    Board board = forcing_records::seed(head);
    std::vector<Node> tree;
    std::vector<int> stack;
    while (stream >> token) {
      Node node{forcing_records::header(token), {}};
      auto count = node.record.children;
      if (count > stack.size())
        throw std::runtime_error("missing children");
      node.children.assign(stack.end() - count, stack.end());
      stack.resize(stack.size() - count);
      stack.push_back(tree.size());
      tree.push_back(std::move(node));
    }
    if (stack.size() != 1)
      throw std::runtime_error("unbalanced forcing tree");
    output << head;
    generator.visit(tree, stack[0], board);
    output << '\n';
  }
  std::cout << "nodes " << generator.nodes << " local proof steps "
            << generator.steps << " max " << generator.maximum << '\n';
  return output.good() ? 0 : 2;
}
