// Gather violated edges for X, Y, Y+gap(X). Inputs are exact additive
// encodings, and the caller builds the dictionary of permitted anchors.
#include <algorithm>
#include <cstdint>
#include <numeric>
#include <random>
#include <unordered_map>
#include <vector>
extern "C" int violations(int n, const uint64_t* vs, const uint64_t* gaps,
                          const int* colors, int per_anchor, int seed, int* out) {
    std::unordered_map<uint64_t,int> ids;
    ids.reserve(n*2);
    for (int i=0;i<n;++i) ids[vs[i]]=i;
    std::vector<int> scan[3];
    std::mt19937 rng(seed);
    for (int i=0;i<n;++i) scan[colors[i]].push_back(i);
    for (auto& v:scan) std::shuffle(v.begin(),v.end(),rng);
    int count=0;
    for (int x=0;x<n;++x) {
        if (!gaps[x]) continue;
        int found=0;
        for (int y:scan[colors[x]]) {
            auto z=ids.find(vs[y]+gaps[x]);
            if (z==ids.end() || colors[z->second]!=colors[x]) continue;
            out[3*count]=x;out[3*count+1]=y;out[3*count+2]=z->second;
            ++count;
            if (++found==per_anchor) break;
        }
    }
    return count;
}
