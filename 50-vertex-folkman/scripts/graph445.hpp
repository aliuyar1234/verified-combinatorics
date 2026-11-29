#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using Mask = uint32_t;
struct Graph {
    int n;
    std::array<Mask, 23> a{};
    void toggle(int u, int v) {
        a[u] ^= 1u << v;
        a[v] ^= 1u << u;
    }
    bool clique(Mask vertices, int k) const {
        if (!k)
            return true;
        while (std::popcount(vertices) >= k) {
            int u = std::countr_zero(vertices);
            vertices &= vertices - 1;
            if (clique(vertices & a[u], k - 1))
                return true;
        }
        return false;
    }
    // Assign in vertex order. The older vertices of each color already avoid K4.
    int count(int v, Mask red, Mask blue, int limit) const {
        if (v == n)
            return 1;
        int c = 0;
        if (!clique(a[v] & red, 3))
            c = count(v + 1, red | (1u << v), blue, limit);
        if (c < limit && !clique(a[v] & blue, 3))
            c += count(v + 1, red, blue | (1u << v), limit - c);
        return c;
    }
    int score(int limit) const { return count(1, 1, 0, limit); }
    void report() const {
        std::cout << "arrow " << n;
        for (int i = 0; i < n; i++)
            std::cout << " " << a[i];
        std::cout << std::endl;
    }
};
