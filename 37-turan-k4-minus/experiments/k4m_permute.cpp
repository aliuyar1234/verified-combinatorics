// Read order/mask lines. Write the images under all order-seven permutations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using Mask = std::uint64_t;
int main() {
  int index[7][7][7];
  std::vector<std::array<int, 3>> triples;
  for (int k = 2; k < 7; k++)
    for (int j = 1; j < k; j++)
      for (int i = 0; i < j; i++) {
        std::array<int, 3> t{i, j, k};
        int id = triples.size();
        triples.push_back(t);
        do {
          index[t[0]][t[1]][t[2]] = id;
        } while (std::next_permutation(t.begin(), t.end()));
      }
  using Table = std::array<std::array<Mask, 256>, 5>;
  std::vector<Table> tables;
  std::array<int, 7> p{0, 1, 2, 3, 4, 5, 6};
  do {
    auto &tab = tables.emplace_back(Table{});
    for (int i = 0; i < 35; i++) {
      auto [a, b, c] = triples[i];
      Mask bit = Mask(1) << index[p[a]][p[b]][p[c]];
      for (int byte = 0; byte < 256; ++byte)
        if (byte & (1 << (i % 8)))
          tab[i / 8][byte] |= bit;
    }
  } while (std::next_permutation(p.begin(), p.end()));
  int n;
  Mask h;
  while (std::cin >> n >> h)
    if (n == 7) {
      for (const auto &tab : tables) {
        Mask m = 0;
        for (int j = 0; j < 5; ++j)
          m |= tab[j][(h >> (8 * j)) & 255];
        std::cout.write(reinterpret_cast<const char *>(&m), sizeof(m));
      }
    }
}
