// A box is the family of increasing tuples dominated coordinate by coordinate
// by its top. Subtracting a new positive box p from the uncovered part of a
// query box t removes exactly its uncovered intersection, with top min(t,p).
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <numeric>
#include <utility>
#include <vector>

using Box = std::array<int, 8>;

struct Lattice {
    int n, k, size, goal;
    int choose[41][10]{};
    int rankTerm[8][40]{};
    int parentJump[8][40]{};
    std::vector<int> base, uncovered, frontier;
    std::vector<Box> history;
    std::vector<std::array<std::uint8_t, 8>> frontierBoxes;

    struct Snapshot {
        std::vector<Box> path;
        std::vector<int> counts;
        int cap, known;
    };
    std::vector<Snapshot> snapshots;
    int cap = 0;
    int known = 0;
    bool frontierReady = false;

    Lattice(int groundSize, int subsetSize) : n(groundSize), k(subsetSize) {
        for (int a = 0; a <= n; ++a) {
            choose[a][0] = 1;
            for (int b = 1; b <= k && b <= a; ++b)
                choose[a][b] = choose[a - 1][b - 1] + choose[a - 1][b];
        }
        size = choose[n][k];
        goal = choose[n - 1][k - 1];
        for (int j = 0; j < k; ++j) {
            for (int v = 0; v < n; ++v) {
                rankTerm[j][v] = choose[n - v - 1][k - j];
                parentJump[j][v] = choose[n - v - 1][k - j - 1];
            }
        }
        // Prefix sums in decreasing coordinate order count every dominated
        // tuple once. Moving the right coordinates first preserves strict order.
        base.assign(size, 1);
        for (int j = k - 1; j >= 0; --j) {
            Box top{};
            std::iota(top.begin(), top.begin() + k, 0);
            for (int i = 0; i < size; ++i) {
                const int floor = j == 0 ? 0 : top[j - 1] + 1;
                if (top[j] > floor) base[i] += base[i - parentJump[j][top[j]]];
                advance(top);
            }
        }
        reset();
    }

    void advance(Box &top) const {
        int j = k - 1;
        while (j >= 0 && top[j] == n - k + j) --j;
        if (j < 0) return;
        ++top[j];
        for (++j; j < k; ++j) top[j] = top[j - 1] + 1;
    }

    int rank(const Box &top) const {
        int result = size - 1;
        for (int j = 0; j < k; ++j) result -= rankTerm[j][top[j]];
        return result;
    }

    void decode(int id, Box &top) const {
        int remainder = size - 1 - id;
        int low = 0;
        for (int j = 0; j < k; ++j) {
            int high = n - k + j;
            while (low < high) {
                const int mid = (low + high) / 2;
                if (rankTerm[j][mid] > remainder) low = mid + 1;
                else high = mid;
            }
            top[j] = low;
            remainder -= rankTerm[j][low];
            ++low;
        }
    }

    void reset() {
        cap = 0;
        known = 0;
        history.clear();
        uncovered.assign(base.begin(), base.begin() + goal);
    }

    // Only first-coordinate strata reached by positive boxes need storage.
    void expand(int newCap) {
        if (newCap <= cap) return;
        uncovered.resize(size - choose[n - newCap - 1][k]);
        for (int first = cap + 1; first <= newCap; ++first) {
            const int start = size - choose[n - first][k];
            const int end = size - choose[n - first - 1][k];
            const int shift = rankTerm[0][cap] - rankTerm[0][first];
            for (int i = start; i < end; ++i)
                uncovered[i] = base[i] - base[i - shift] + uncovered[i - shift];
        }
        cap = newCap;
    }

    void update(const Box &positive) {
        expand(positive[0]);
        // The coordinatewise meet has rank at most the query. Visit ranks in
        // descending order so every subtraction reads the previous counts.
        int end = static_cast<int>(uncovered.size());
        auto visit = [&](auto &&self, int j, int low, int partialRank) -> void {
            if (j == k - 1) {
                const int split = std::max(low, positive[j]);
                const int clipped = partialRank - rankTerm[j][positive[j]];
                const int subtract = uncovered[clipped];
                const int middle = end - (n - split);
                for (int i = end - 1; i >= middle; --i) uncovered[i] -= subtract;
                const int begin = middle - (split - low);
                if (begin < middle) {
                    const int offset = begin - (partialRank - rankTerm[j][low]);
                    if (offset == 0) {
                        std::fill(uncovered.begin() + begin, uncovered.begin() + middle, 0);
                    } else {
                        for (int i = middle - 1; i >= begin; --i)
                            uncovered[i] -= uncovered[i - offset];
                    }
                }
                end = begin;
                return;
            }
            const int high = j == 0 ? cap : n - k + j;
            for (int v = high; v >= low; --v)
                self(self, j + 1, v + 1, partialRank - rankTerm[j][std::min(v, positive[j])]);
        };
        visit(visit, 0, 0, size - 1);
        known = base[uncovered.size() - 1] - uncovered.back();
        history.push_back(positive);
    }

    void select(int length, const int *ids) {
        auto prefix = [&](const std::vector<Box> &path) {
            if (path.size() > static_cast<size_t>(length)) return false;
            for (size_t j = 0; j < path.size(); ++j)
                if (rank(path[j]) != ids[j]) return false;
            return true;
        };
        const bool extends = prefix(history);
        if (extends && history.size() == static_cast<size_t>(length)) return;
        frontierReady = false;
        if (!extends) {
            const Snapshot *best = nullptr;
            for (const auto &saved : snapshots) {
                if (prefix(saved.path) && (!best || saved.path.size() > best->path.size()))
                    best = &saved;
            }
            if (best) {
                history = best->path;
                uncovered = best->counts;
                cap = best->cap;
                known = best->known;
            } else {
                reset();
            }
        }
        for (int j = static_cast<int>(history.size()); j < length; ++j) {
            if (j > 0 && j % 8 == 0) {
                if (snapshots.size() == 3) snapshots.erase(snapshots.begin());
                snapshots.push_back({history, uncovered, cap, known});
            }
            Box positive{};
            decode(ids[j], positive);
            update(positive);
        }
    }

    int volume(int id, int first) const {
        if (first <= cap) return known + uncovered[id];
        const int clipped = id - rankTerm[0][cap] + rankTerm[0][first];
        return known + base[id] - base[clipped] + uncovered[clipped];
    }

    void find() {
        if (frontierReady) return;
        frontier.clear();
        frontierBoxes.clear();
        Box top{};
        auto recordMinimal = [&](int id) {
            for (int j = 0; j < k; ++j) {
                const int floor = j == 0 ? 0 : top[j - 1] + 1;
                if (top[j] <= floor) continue;
                const int parent = id - parentJump[j][top[j]];
                if (volume(parent, top[0] - (j == 0)) >= goal) return;
            }
            frontier.push_back(id);
            std::array<std::uint8_t, 8> box{};
            std::copy_n(top.begin(), k, box.begin());
            frontierBoxes.push_back(box);
        };
        auto visit = [&](auto &&self, int j, int low, int partialRank) -> void {
            int largest = partialRank;
            for (int t = j; t < k; ++t) largest -= rankTerm[t][n - k + t];
            if (volume(largest, j == 0 ? n - k : top[0]) < goal) return;

            int smallest = partialRank;
            for (int t = j; t < k; ++t) {
                top[t] = low + t - j;
                smallest -= rankTerm[t][top[t]];
            }
            if (volume(smallest, top[0]) >= goal) {
                recordMinimal(smallest);
                return;
            }
            if (j == k - 1) {
                int high = n - 1;
                while (low < high) {
                    const int mid = (low + high) / 2;
                    if (volume(partialRank - rankTerm[j][mid], top[0]) < goal) low = mid + 1;
                    else high = mid;
                }
                top[j] = low;
                recordMinimal(partialRank - rankTerm[j][low]);
                return;
            }
            for (int v = low; v <= n - k + j; ++v) {
                top[j] = v;
                self(self, j + 1, v + 1, partialRank - rankTerm[j][v]);
            }
        };
        visit(visit, 0, 0, size - 1);
        frontierReady = true;
    }
};

extern "C" {
Lattice *lattice_new(int n, int k) { return new Lattice(n, k); }
void lattice_free(Lattice *lattice) { delete lattice; }
int lattice_known(Lattice *lattice) { return lattice->known; }

int lattice_front(Lattice *lattice, int length, const int *positive, int **out) {
    lattice->select(length, positive);
    lattice->find();
    *out = lattice->frontier.data();
    return static_cast<int>(lattice->frontier.size());
}

// Return the most violated rows of the entire minimal antichain. The rows are
// kept in coordinate form during frontier construction, so a separation pass
// need not rebuild a dense LP matrix or decode the lexicographic ranks.
int lattice_separate(const Lattice *lattice, const double *weights, double bound, int capacity, int *ids) {
    using Hit = std::pair<double, int>;
    std::vector<Hit> hits;
    hits.reserve(capacity);
    std::greater<Hit> smallestFirst;
    double cutoff = bound + 1e-7;
    for (size_t i = 0; i < lattice->frontierBoxes.size(); ++i) {
        const auto &box = lattice->frontierBoxes[i];
        double sum = 0;
        for (int j = 0; j < lattice->k; ++j) sum += weights[box[j]];
        if (sum <= cutoff) continue;
        if (hits.size() == static_cast<size_t>(capacity)) {
            std::pop_heap(hits.begin(), hits.end(), smallestFirst);
            hits.pop_back();
        }
        hits.emplace_back(sum, lattice->frontier[i]);
        std::push_heap(hits.begin(), hits.end(), smallestFirst);
        if (hits.size() == static_cast<size_t>(capacity)) cutoff = hits.front().first;
    }
    for (size_t i = 0; i < hits.size(); ++i) ids[i] = hits[i].second;
    return static_cast<int>(hits.size());
}

void lattice_query(Lattice *lattice, int length, const int *ids, int *boxes, int *sizes) {
    for (int i = 0; i < length; ++i) {
        Box top{};
        lattice->decode(ids[i], top);
        std::copy_n(top.data(), lattice->k, boxes + i * lattice->k);
        sizes[i] = lattice->volume(ids[i], top[0]);
    }
}
}
