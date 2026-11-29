// Identify repeated subtrees and emit explicit isomorphism witnesses.
#include "forcing_records.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using W = uint64_t;
using forcing_records::Board;
using forcing_records::Row;
W mix(W z) {
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
// Invariant colours partition the rows. The kernel certificate preserves
// input order inside ties. The global table explores all orders inside ties.
// In both modes the final key records exact equality in each column.
struct Pose {
  array<int, 32> order{};
  array<int, 6> cols{};
};
string encodeOrder(const Board &b, const array<int, 32> &order, Pose *iso) {
  int n = b.size();
  array<array<unsigned char, 32>, 6> cols{};
  for (int p = 0; p < 6; p++) {
    unsigned char rename[32] = {}, nr = 0;
    for (int j = 0; j < n; j++) {
      auto &v = rename[b[order[j]][p]];
      if (!v)
        v = ++nr;
      cols[p][j] = v;
    }
  }
  array<int, 6> partOrder{0, 1, 2, 3, 4, 5};
  sort(partOrder.begin(), partOrder.end(), [&](int a, int c) {
    return cols[a] != cols[c] ? cols[a] < cols[c] : a < c;
  });
  if (iso) {
    iso->order = order;
    iso->cols = partOrder;
  }
  string s;
  s.reserve(n * 6);
  for (int p : partOrder)
    s.append(reinterpret_cast<const char *>(cols[p].data()), n);
  return s;
}
string canon(const Board &b, Pose *iso = nullptr, bool exact = false) {
  if (b.size() > 32)
    throw runtime_error("row permutation exceeds five-bit index");
  int n = b.size();
  W row[32] = {}, next[32] = {}, part[6] = {}, block[6][32] = {};
  for (int j = 0; j < n; j++)
    row[j] = 1;
  for (int round = 0; round < 3; round++) {
    for (int p = 0; p < 6; p++) {
      fill_n(block[p], 32, 0);
      for (int j = 0; j < n; j++)
        block[p][b[j][p]] += mix(row[j]);
      part[p] = 0;
      for (int v = 0; v < 32; v++)
        if (block[p][v])
          part[p] += mix(block[p][v]);
    }
    for (int j = 0; j < n; j++) {
      next[j] = 0;
      for (int p = 0; p < 6; p++)
        next[j] += mix(mix(part[p]) + block[p][b[j][p]]);
    }
    copy_n(next, n, row);
  }
  array<int, 32> order{};
  iota(order.begin(), order.begin() + n, 0);
  sort(order.begin(), order.begin() + n, [&](int a, int c) {
    return row[a] != row[c] ? row[a] < row[c] : a < c;
  });
  if (!exact)
    return encodeOrder(b, order, iso);

  // Permute rows only within equal colour classes. A transposition that
  // preserves each column's equality relation has no effect on the key.
  array<array<bool, 32>, 32> twins{};
  int frequency[6][32] = {};
  for (const auto &r : b)
    for (int p = 0; p < 6; ++p)
      ++frequency[p][r[p]];
  for (int i = 0; i < n; ++i)
    for (int j = i + 1; j < n; ++j) {
      if (row[i] != row[j]) continue;
      bool same = true;
      for (int p = 0; p < 6; ++p)
        if (b[i][p] != b[j][p] &&
            (frequency[p][b[i][p]] != 1 || frequency[p][b[j][p]] != 1))
          same = false;
      twins[i][j] = twins[j][i] = same;
    }
  string best;
  auto arrange = [&](auto &&self, int pos) -> void {
    if (pos == n) {
      Pose proposal;
      auto key = encodeOrder(b, order, iso ? &proposal : nullptr);
      if (best.empty() || key < best) {
        best = std::move(key);
        if (iso) *iso = proposal;
      }
      return;
    }
    for (int j = pos; j < n && row[order[j]] == row[order[pos]]; ++j) {
      bool redundant = false;
      for (int k = pos; k < j; ++k)
        if (twins[order[k]][order[j]]) { redundant = true; break; }
      if (redundant) continue;
      swap(order[pos], order[j]);
      self(self, pos + 1);
      swap(order[pos], order[j]);
    }
  };
  arrange(arrange, 0);
  return best;
}
struct Node {
  Row row{};
  vector<int> kids;
  string literal;
  int shape = -1, size = 1;
};
struct Representative {
  int id;
  Board board;
  Pose pose;
};
struct Quotient {
  vector<Node> nodes;
  unordered_map<string, int> shapes;
  vector<int> counts;
  unordered_map<int, Representative> owners;
  ostream &output;
  int emitted = 0, aliases = 0;
  explicit Quotient(ostream &file) : output(file) {}
  void count(int index, Board &board) {
    auto &n = nodes[index];
    auto [it, added] = shapes.emplace(canon(board), shapes.size());
    if (added)
      counts.push_back(0);
    n.shape = it->second;
    counts[n.shape]++;
    for (int k : n.kids) {
      board.insert(board.begin(), nodes[k].row);
      count(k, board);
      board.erase(board.begin());
      n.size += nodes[k].size;
    }
  }
  void reference(const Node &n, const Board &source,
                 const Representative &dst, bool exact = false) {
    Pose src;
    canon(source, &src, exact);
    int rows[32] = {}, parts[6] = {};
    int size = source.size();
    for (int a = 0; a < size; a++)
      rows[dst.pose.order[a]] = src.order[a];
    for (int i = 0; i < 6; i++)
      parts[dst.pose.cols[i]] = src.cols[i];
    string enc(96, '0'), dec(96, '0');
    const char *hex = "0123456789abcdef";
    int partWord = 0, rowWord = 0;
    for (int p = 0; p < 6; p++) {
      partWord |= parts[p] << (3 * p);
      rowWord |= n.row[p] << (4 * p);
      for (int a = 0; a < size; a++) {
        int old = source[rows[a]][parts[p]], v = dst.board[a][p];
        enc[95 - (p * 16 + old)] = hex[v];
        dec[95 - (p * 16 + v)] = hex[old];
      }
    }
    // Row selectors are base 32; write each index as a single alphabet symbol.
    output << " @" << std::hex << rowWord << ',' << dst.id << ',';
    for (int a = 0; a < size; a++)
      output << "0123456789abcdefghijklmnopqrstuv"[rows[a]];
    output << ',' << partWord << ',' << enc << ',' << dec;
    aliases++;
  }
  void emitGlobal(int index, Board &board, unordered_map<string, Representative> &table) {
    const auto &node = nodes[index];
    Pose pose;
    auto key = canon(board, &pose, true);
    auto previous = table.find(key);
    if (previous != table.end()) {
      reference(node, board, previous->second, true);
      return;
    }
    for (int child : node.kids) {
      board.insert(board.begin(), nodes[child].row);
      emitGlobal(child, board, table);
      board.erase(board.begin());
    }
    // A future reference can only point to a complete, earlier proof.
    int id = table.size() + 1;
    table.emplace(std::move(key), Representative{id, board, pose});
    output << ' ' << node.literal << ',' << std::hex << id;
    ++emitted;
  }

  void emit(int index, Board &board) {
    const auto &n = nodes[index];
    auto it = owners.find(n.shape);
    if (it != owners.end()) {
      reference(n, board, it->second);
      return;
    }
    for (int k : n.kids) {
      board.insert(board.begin(), nodes[k].row);
      emit(k, board);
      board.erase(board.begin());
    }
    int id = 0;
    if (n.size >= 4 && counts[n.shape] > 1) {
      Pose p;
      canon(board, &p);
      id = owners.size() + 1;
      owners.emplace(n.shape, Representative{id, board, p});
    }
    output << ' ' << n.literal << ',' << std::hex << id;
    emitted++;
  }
};
int main(int argc, char **argv) {
  const bool global = argc == 4 && string(argv[3]) == "--global";
  if (argc != 3 && !global)
    return 2;
  ifstream input(argv[1]);
  ofstream out(argv[2]);
  if (!input || !out)
    return 2;
  size_t emitted = 0, aliases = 0;
  string line;
  unordered_map<string, Representative> globalTable;
  while (getline(input, line)) {
    istringstream stream(line);
    string header, t;
    stream >> header;
    Board b = forcing_records::seed(header);
    Quotient q(out);
    vector<int> stack;
    while (stream >> t) {
      auto record = forcing_records::header(t);
      auto k = record.children;
      if (k > stack.size())
        throw runtime_error("missing subtrees");
      Node n{};
      n.literal = t;
      n.row = record.incoming;
      n.kids.assign(stack.end() - k, stack.end());
      stack.resize(stack.size() - k);
      stack.push_back(q.nodes.size());
      q.nodes.push_back(std::move(n));
    }
    if (stack.size() != 1)
      throw runtime_error("invalid root");
    out << header;
    if (global) {
      q.emitGlobal(stack[0], b, globalTable);
    } else {
      q.count(stack[0], b);
      q.emit(stack[0], b);
    }
    out << '\n';
    emitted += q.emitted;
    aliases += q.aliases;
  }
  cout << emitted << " forcing nodes; " << aliases << " references\n";
  return out.good() ? 0 : 2;
}
