// Each worker solves a row of independent packing problems. A zero pair of
// maps means the exact matcher exhausted that pair without a witness.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <thread>
#include <vector>

extern "C" int split_graph(int, unsigned*, unsigned*, unsigned*, int*, int*);

extern "C" void batch_split(int n, unsigned* host, int nt, unsigned* trees,
                            int nr, unsigned* residuals, unsigned workers,
                            std::uint64_t* maps) {
    if (n < 2 || n > 16 || nt <= 0 || nr <= 0) return;
    std::atomic<int> next{0};
    std::vector<std::jthread> pool;
    for (unsigned w = 0; w < std::min(workers, static_cast<unsigned>(nt)); ++w)
        pool.emplace_back([&] {
            for (int i; (i = next.fetch_add(1)) < nt;) {
                for (int j = 0; j < nr; ++j) {
                    int a[16], b[16];
                    auto* out = maps + 2 * (i * nr + j);
                    if (split_graph(n, host, trees + n*i, residuals + n*j, a, b)) {
                        for (int k = 0; k < n; ++k) {
                            out[0] |= std::uint64_t(a[k]) << (4*k);
                            out[1] |= std::uint64_t(b[k]) << (4*k);
                        }
                    }
                }
            }
        });
}
