// Finite isomorphism test for uniform families of matchings. An invariant may
// reject a comparison; acceptance always builds explicit vertex bijections.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <map>
#include <numeric>
#include <utility>
#include <vector>

template <int N, int M> class SupportOrbits {
  using Word = std::uint64_t;
  using Edge = std::pair<int, int>;
  using Family = std::array<std::array<Edge, M>, N>;
  using Signature = std::array<Word, N>;
  static constexpr int V = N * M + M;
  struct Entry {
    Family f;
    Signature colors{};
    std::array<std::array<Word, M>, N> edges{};
    Signature key{};
  };
  std::map<Signature, std::vector<Entry>> buckets;
  size_t total = 0;
  static Word mix(Word x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
  }
  static Entry describe(Family const &f) {
    Entry d{};
    d.f = f;
    std::array<Word, V> left{}, right{};
    // Regular boards can give every vertex the same degree. Each edge also
    // remembers its component size in the union of each pair of colors.
    // These alternating paths and cycles distinguish many regular boards.
    std::array<std::array<Word, M>, N> seed{};
    if constexpr (N >= 5) {
      for (int c = 0; c < N; c++)
        for (int t = 0; t < c; t++) {
          std::array<int, 2 * M> parent{}, size{};
          std::iota(parent.begin(), parent.end(), 0);
          auto root = [&](int i) {
            while (i != parent[i])
              i = parent[i];
            return i;
          };
          for (int i = 0; i < M; i++)
            for (int j = 0; j < M; j++) {
              auto [a, b] = f[c][i];
              auto [x, y] = f[t][j];
              if (a == x || b == y)
                parent[root(i)] = root(M + j);
            }
          for (int i = 0; i < 2 * M; i++)
            size[root(i)]++;
          for (int i = 0; i < M; i++) {
            seed[c][i] += mix(size[root(i)]);
            seed[t][i] += mix(size[root(M + i)]);
          }
        }
    }
    for (int round = 0; round < 3; round++) {
      std::array<Word, V> nl{}, nr{};
      Signature nc{};
      for (int c = 0; c < N; c++)
        for (int i = 0; i < M; i++) {
          auto [u, v] = f[c][i];
          Word h = mix(seed[c][i] + 1234 + 3 * left[u] + 7 * right[v] +
                       11 * d.colors[c]);
          d.edges[c][i] = h;
          nl[u] += h;
          nr[v] += h;
          nc[c] += h;
        }
      left = nl;
      right = nr;
      d.colors = nc;
    }
    d.key = d.colors;
    std::sort(d.key.begin(), d.key.end());
    return d;
  }
  struct Maps {
    std::array<int, V> l{}, r{}, il{}, ir{};
  };
  static bool bind(std::array<int, V> &f, std::array<int, V> &inv, int x,
                   int y) {
    if (f[x] || inv[y])
      return f[x] == y + 1 && inv[y] == x + 1;
    f[x] = y + 1;
    inv[y] = x + 1;
    return true;
  }
  static bool extend(Entry const &a, Entry const &b, int c, int t, int i,
                     unsigned colors, unsigned slots, Maps const &maps) {
    if (i == M)
      return next(a, b, c + 1, colors, maps);
    auto [u, v] = a.f[c][i];
    for (int j = 0; j < M; j++)
      if (!(slots >> j & 1) && a.edges[c][i] == b.edges[t][j]) {
        auto [x, y] = b.f[t][j];
        auto g = maps;
        if (bind(g.l, g.il, u, x) && bind(g.r, g.ir, v, y) &&
            extend(a, b, c, t, i + 1, colors, slots | (1u << j), g))
          return true;
      }
    return false;
  }
  static bool next(Entry const &a, Entry const &b, int c, unsigned colors,
                   Maps const &maps) {
    if (c == N)
      return true;
    for (int t = 0; t < N; t++)
      if (!(colors >> t & 1) && a.colors[c] == b.colors[t] &&
          extend(a, b, c, t, 0, colors | (1u << t), 0, maps))
        return true;
    return false;
  }

public:
  bool insert(Family const &f) {
    auto d = describe(f);
    auto &bucket = buckets[d.key];
    for (auto const &e : bucket)
      if (next(d, e, 0, 0, Maps{}))
        return false;
    bucket.push_back(d);
    ++total;
    return true;
  }
  size_t size() const { return total; }
};
