#pragma once
#include "graph445.hpp"
#include <unordered_set>

// An avoiding coloring in which the new vertex is red supplies an exact
// necessary condition: its neighborhood must include a triangle in the red core.
class AddVertex {
    const Graph &core;
    std::vector<Mask> triangles;
    std::vector<std::vector<Mask>> obligations;
    std::unordered_set<Mask> failed;
    Mask redWitness{}, solution{};

    bool color(int v, Mask neighborhood, Mask red, Mask blue) {
        if (v == core.n) {
            redWitness = red;
            return true;
        }
        Mask b = 1u << v;
        if (!core.clique(core.a[v] & blue, 3) && color(v + 1, neighborhood, red, blue | b))
            return true;
        Mask r = core.a[v] & red;
        return !core.clique(r, 3) && (!(b & neighborhood) || !core.clique(r & neighborhood, 2)) &&
               color(v + 1, neighborhood, red | b, blue);
    }
    bool search(Mask s) {
        if (failed.contains(s))
            return false;
        std::vector<Mask> next;
        bool found = false;
        for (const auto &req : obligations) {
            if (std::any_of(req.begin(), req.end(), [s](Mask t) { return (t & s) == t; }))
                continue;
            std::vector<Mask> options;
            for (Mask t : req)
                if (!core.clique(t | s, 4))
                    options.push_back(t | s);
            if (!found || options.size() < next.size()) {
                next = std::move(options);
                found = true;
            }
            if (next.empty())
                break;
        }
        if (!found) {
            if (!color(0, s, 0, 0)) {
                solution = s;
                return true;
            }
            std::vector<Mask> req;
            for (Mask t : triangles)
                if ((redWitness & t) == t) {
                    req.push_back(t);
                    if (!core.clique(t | s, 4))
                        next.push_back(t | s);
                }
            obligations.push_back(std::move(req));
        }
        for (Mask t : next)
            if (search(t))
                return true;
        failed.insert(s);
        return false;
    }

  public:
    explicit AddVertex(const Graph &g) : core(g) {
        for (int i = 0; i < core.n; i++)
            for (int j = i + 1; j < core.n; j++)
                if (g.a[i] & (1u << j))
                    for (Mask x = g.a[i] & g.a[j] & ~((2u << j) - 1); x; x &= x - 1)
                        triangles.push_back((1u << i) | (1u << j) | (x & -x));
    }
    bool solve() {
        if (!search(0))
            return false;
        Graph g = core;
        g.n = core.n + 1;
        for (int i = 0; i < core.n; i++)
            if (solution & (1u << i))
                g.toggle(i, core.n);
        if (g.clique((1u << g.n) - 1, 5) || g.score(1))
            std::abort();
        g.report();
        return true;
    }
};
