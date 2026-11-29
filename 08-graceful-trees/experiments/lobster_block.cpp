// Exact small-tree labeling search. Input: n, cut (-1 for ordinary), then
// parent, colour (1 means high), fixed label (-1 means free) for each vertex.
// A vertex's parent has smaller index; vertex zero is its own parent.
#include <cstdlib>
#include <iostream>
#include <vector>
using std::vector;

struct Search {
    int n, cut;
    vector<int> parent, colour, label, owner, twin;
    bool range(int v, int x) const {
        return cut < 0 || ((x >= cut) == (colour[v] == 1));
    }
    bool fits(int v, int x) const {
        if (label[v] >= 0) return label[v] == x;
        return owner[x] < 0 && range(v, x);
    }
    // Free sibling leaves with identical constraints are interchangeable.
    bool freshTwin(int v) const {
        return label[v] >= 0 || twin[v] < 0 || label[twin[v]] >= 0;
    }
    void assign(int v, int x) { label[v] = x; owner[x] = v; }
    void release(int v) { owner[label[v]] = -1; label[v] = -1; }
    bool solve() {
        vector<bool> used(n);
        for (int v=1; v<n; ++v) {
            if (label[v]<0 || label[parent[v]]<0) continue;
            int d = std::abs(label[v]-label[parent[v]]);
            if (!d || used[d]) return false;
            used[d] = true;
        }
        // Every completion places the largest missing difference on some edge.
        int d = n-1;
        while (d && used[d]) --d;
        if (!d) return true;
        for (int x=0; x+d<n; ++x) {
            int y = x+d;
            for (int v=1; v<n; ++v) {
                int p = parent[v];
                if (!freshTwin(v) || !freshTwin(p)) continue;
                for (int flip=0; flip<2; ++flip) {
                    int a = flip ? y : x, b = flip ? x : y;
                    if (!fits(v,a) || !fits(p,b)) continue;
                    bool av = label[v]<0, ap = label[p]<0;
                    if (av) assign(v,a);
                    if (ap) assign(p,b);
                    if (solve()) return true;
                    if (av) release(v);
                    if (ap) release(p);
                }
            }
        }
        return false;
    }
    void run() {
        parent.resize(n); colour.resize(n); label.assign(n,-1);
        owner.assign(n,-1); twin.assign(n,-1);
        vector<int> fixed(n), children(n);
        bool ok = true;
        for (int i=0;i<n;++i) {
            std::cin >> parent[i] >> colour[i] >> fixed[i];
            if (i) ++children[parent[i]];
            if (fixed[i]>=0) {
                if (fixed[i]>=n || !fits(i,fixed[i])) ok=false;
                else assign(i,fixed[i]);
            }
        }
        vector<int> last(n,-1);
        for (int i=1;i<n;++i)
            if (!children[i] && fixed[i]<0) {
                twin[i]=last[parent[i]];
                last[parent[i]]=i;
            }
        if (ok && n==1 && label[0]<0) assign(0,0);
        if (!ok || !solve()) std::cout << '-';
        else for (int v : label) std::cout << v << ' ';
        std::cout << std::endl;
    }
};
int main() {
    Search s;
    while (std::cin >> s.n >> s.cut) s.run();
}
