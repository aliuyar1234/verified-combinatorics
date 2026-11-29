#pragma once
#include <array>
#include <cstdint>
#include <vector>

using Mask = uint64_t;
using Path = std::vector<int>;
static Mask bit(int x) { return Mask(1) << x; }
static int first(Mask m) { return __builtin_ctzll(m); }
static int count(Mask m) { return __builtin_popcountll(m); }

struct Graph {
    int n = 0;
    std::array<Mask,64> pos{}, neg{};
    Mask vertices() const { return bit(n)-1; }
    void set(int a, int b, bool edge) {
        auto &rows = edge ? pos : neg;
        rows[a] |= bit(b);
        rows[b] |= bit(a);
    }
};

// The only new cycle after inserting uv must contain uv.
static bool cycle(const Graph &g, int dest, int length, Mask used, Path &p) {
    int u = p.back();
    if (int(p.size()) == length-1) {
        if (!(g.pos[u] & bit(dest))) return false;
        p.push_back(dest);
        return true;
    }
    Mask next = g.pos[u] & ~used & ~bit(dest);
    while (next) {
        int v = first(next);
        next &= next-1;
        p.push_back(v);
        if (cycle(g,dest,length,used|bit(v),p)) return true;
        p.pop_back();
    }
    return false;
}
