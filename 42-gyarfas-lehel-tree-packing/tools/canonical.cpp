// Canonical adjacency rows for small undirected graphs. Refine an ordered
// partition by neighbour counts and individualise one unresolved cell.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <map>
#include <vector>

namespace {
constexpr int capacity = 16;
using Cell = std::vector<int>;
using Partition = std::vector<Cell>;
using Code = std::array<std::uint16_t,capacity>;

class Canonical {
    const unsigned* graph;
    int n;
    bool found = false;
    Code least{};

    void refine(Partition& cells) const {
        for (;;) {
            Partition next;
            std::vector<unsigned> masks;
            for (const Cell& cell : cells) {
                unsigned mask = 0;
                for (int v : cell) mask |= 1u << v;
                masks.push_back(mask);
            }
            for (const Cell& cell : cells) {
                std::map<std::array<unsigned char,capacity>, Cell> groups;
                for (int v : cell) {
                    std::array<unsigned char,capacity> signature{};
                    for (size_t i = 0; i < masks.size(); ++i)
                        signature[i] = std::popcount(graph[v] & masks[i]);
                    groups[signature].push_back(v);
                }
                for (auto& [signature, group] : groups) next.push_back(std::move(group));
            }
            if (next.size() == cells.size()) return;
            cells = std::move(next);
        }
    }

    bool twins(int a, int b) const {
        return ((graph[a] ^ graph[b]) & ~((1u << a) | (1u << b))) == 0;
    }

    void search(Partition cells) {
        refine(cells);
        size_t chosen = cells.size();
        for (size_t i = 0; i < cells.size(); ++i) {
            const Cell& cell = cells[i];
            if (std::all_of(cell.begin(),cell.end(),[&](int v) { return twins(v,cell[0]); }))
                continue;
            if (chosen == cells.size() || cell.size() < cells[chosen].size()) chosen = i;
        }
        if (chosen == cells.size()) {
            Cell labels;
            for (const Cell& cell : cells) labels.insert(labels.end(),cell.begin(),cell.end());
            Code result{};
            for (int a = 0; a < n; ++a)
                for (int b = 0; b < n; ++b)
                    if (graph[labels[a]] & (1u << labels[b])) result[a] |= 1u << b;
            if (!found || result < least) least = result;
            found = true;
            return;
        }
        Cell tried;
        for (int v : cells[chosen]) {
            if (std::any_of(tried.begin(),tried.end(),[&](int w) { return twins(v,w); })) continue;
            tried.push_back(v);
            Partition split = cells;
            std::erase(split[chosen],v);
            split.insert(split.begin()+chosen, Cell{v});
            search(std::move(split));
        }
    }

public:
    Canonical(const unsigned* input, int size) : graph(input), n(size) {}
    Code run() {
        Cell all;
        for (int i = 0; i < n; ++i) all.push_back(i);
        search({all});
        return least;
    }
};
}

extern "C" int canonical_graph(int n, const unsigned* graph, std::uint16_t* result) {
    if (n < 1 || n > capacity) return 0;
    auto code = Canonical(graph,n).run();
    std::copy_n(code.begin(),n,result);
    return 1;
}
