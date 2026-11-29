// Enumerate the embeddings of a spanning tree in a fixed host, then match
// the next tree and a certified residual into the unused edges.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <vector>

extern "C" int split_graph(int, unsigned*, unsigned*, unsigned*, int*, int*);

namespace {
constexpr int capacity = 16;

struct Search {
    int n;
    const unsigned* host;
    const unsigned* tree;
    unsigned* nextTree;
    unsigned* core;
    std::uint64_t limit;
    std::uint64_t tested = 0;
    bool incomplete = false;
    std::array<int,capacity> order{}, parent{}, earlierTwin{}, image{};
    int* nextMap = nullptr;
    int* coreMap = nullptr;

    void chooseOrder() {
        parent.fill(-1);
        earlierTwin.fill(-1);
        int root = 0;
        for (int i = 1; i < n; ++i)
            if (std::popcount(tree[i]) > std::popcount(tree[root])) root = i;
        order[0] = root;
        unsigned seen = 1u << root;
        int size = 1;
        for (int j = 0; j < size; ++j) {
            int v = order[j];
            std::vector<int> children;
            for (unsigned m = tree[v] & ~seen; m; m &= m-1)
                children.push_back(std::countr_zero(m));
            std::sort(children.begin(), children.end(), [&](int a, int b) {
                int da = std::popcount(tree[a]), db = std::popcount(tree[b]);
                return da != db ? da > db : a < b;
            });
            int lastLeaf = -1;
            for (int u : children) {
                order[size++] = u;
                parent[u] = v;
                seen |= 1u << u;
                if (std::popcount(tree[u]) == 1) {
                    earlierTwin[u] = lastLeaf;
                    lastLeaf = u;
                }
            }
        }
    }

    bool visit(int depth, unsigned free, std::array<unsigned,capacity>& left) {
        if (depth == n) {
            if (limit && tested == limit) { incomplete = true; return false; }
            ++tested;
            return split_graph(n, left.data(), nextTree, core, nextMap, coreMap);
        }
        int v = order[depth], p = parent[v];
        unsigned candidates = p < 0 ? free : free & host[image[p]];
        if (earlierTwin[v] >= 0)
            candidates &= ~((1u << (1+image[earlierTwin[v]])) - 1);
        while (candidates && !incomplete) {
            int x = std::countr_zero(candidates);
            candidates &= candidates-1;
            if (std::popcount(host[x]) < std::popcount(tree[v])) continue;
            image[v] = x;
            if (p >= 0) {
                left[x] ^= 1u << image[p];
                left[image[p]] ^= 1u << x;
            }
            if (visit(depth+1, free ^ (1u << x), left)) return true;
            if (p >= 0) {
                left[x] ^= 1u << image[p];
                left[image[p]] ^= 1u << x;
            }
        }
        return false;
    }
};
}

// Return 1 for a witness, 0 for exhaustive failure, -1 for the work limit.
// Inputs are the padded graphs used by the order-15 generator.
extern "C" int search_remainders(int n, unsigned* host, unsigned* tree,
        unsigned* nextTree, unsigned* core, std::uint64_t limit,
        int* topMap, int* nextMap, int* coreMap, std::uint64_t* tested) {
    if (n < 2 || n > capacity) return -1;
    Search s{n,host,tree,nextTree,core,limit};
    s.nextMap = nextMap;
    s.coreMap = coreMap;
    s.chooseOrder();
    std::array<unsigned,capacity> left{};
    std::copy_n(host,n,left.begin());
    bool success = s.visit(0,(1u << n)-1,left);
    *tested = s.tested;
    if (success) std::copy_n(s.image.begin(),n,topMap);
    return success ? 1 : s.incomplete ? -1 : 0;
}
