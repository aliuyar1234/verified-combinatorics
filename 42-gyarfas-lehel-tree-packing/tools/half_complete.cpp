// Exhaustive single-tree decomposition of Fishburn's half-complete graph.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using Graph = std::vector<unsigned>;
bool adjacent(const Graph& g, int i, int j) { return (g[i] >> j) & 1u; }
void edge(Graph& g, int i, int j) { g[i] |= 1u << j; g[j] |= 1u << i; }

std::string rooted(const Graph& t, int v, int parent) {
    std::vector<std::string> children;
    for (int w = 0; w < int(t.size()); ++w)
        if (w != parent && adjacent(t, v, w)) children.push_back(rooted(t, w, v));
    std::sort(children.begin(), children.end());
    std::string code = "(";
    for (const auto& child : children) code += child;
    return code + ")";
}

std::map<std::string, Graph> grow(const std::map<std::string, Graph>& old) {
    std::map<std::string, Graph> next;
    for (const auto& [key, t] : old) {
        int n = t.size();
        for (int v = 0; v < n; ++v) {
            Graph u = t;
            u.push_back(0);
            edge(u, v, n);
            std::string best = rooted(u, 0, -1);
            for (int r = 1; r <= n; ++r) best = std::min(best, rooted(u, r, -1));
            next.emplace(best, std::move(u));
        }
    }
    return next;
}

// Embed T and the padded H_(n-2) simultaneously. A candidate for a host
// vertex consists of one unused label of each input. Degrees must add and
// every edge to an assigned vertex must occur exactly as often as in H_n.
struct Entry { int host, tree, residual; };
// Each domain records the residual labels that can accompany one tree label
// at one host vertex. Assigning a triple filters all remaining domains using
// a single row of the residual adjacency matrix.
class Matcher {
    static constexpr int capacity = 20;
    using Domains = std::array<std::array<unsigned,capacity>,capacity>;
    const Graph &host, &tree, &residual;
    int n;
    std::array<unsigned,capacity> olderTree{}, olderResidual{};

    unsigned representatives(unsigned free, const std::array<unsigned,capacity>& twins) const {
        unsigned result = free;
        for (unsigned s = free; s; s &= s-1) {
            int v = std::countr_zero(s);
            if (free & twins[v]) result ^= 1u << v;
        }
        return result;
    }

    bool search(const Domains& d, unsigned hf, unsigned tf, unsigned rf, std::vector<Entry>& used) {
        if (!hf) return true;
        unsigned treps = representatives(tf,olderTree);
        unsigned rreps = representatives(rf,olderResidual);
        int best = -1, minimum = n*n+1;
        for (unsigned hs=hf; hs; hs &= hs-1) {
            int h = std::countr_zero(hs), count = 0;
            for (unsigned ts=treps; ts; ts &= ts-1)
                count += std::popcount(d[h][std::countr_zero(ts)] & rreps);
            if (!count) return false;
            if (count<minimum) { best=h; minimum=count; }
        }
        unsigned remaining = hf ^ (1u<<best);
        for (unsigned ts=treps; ts; ts &= ts-1) {
            int t = std::countr_zero(ts);
            unsigned restTrees = tf ^ (1u<<t);
            for (unsigned rs=d[best][t] & rreps; rs; rs &= rs-1) {
                int r = std::countr_zero(rs);
                Domains next;
                for (unsigned hs=remaining; hs; hs &= hs-1) {
                    int h = std::countr_zero(hs);
                    bool hasEdge = adjacent(host,best,h);
                    for (unsigned vs=restTrees; vs; vs &= vs-1) {
                        int v = std::countr_zero(vs);
                        bool treeEdge = adjacent(tree,t,v);
                        unsigned allowed = hasEdge == treeEdge ? ~residual[r] : hasEdge ? residual[r] : 0u;
                        next[h][v] = d[h][v] & allowed;
                    }
                }
                used.push_back({best,t,r});
                if (search(next,remaining,restTrees,rf ^ (1u<<r),used)) return true;
                used.pop_back();
            }
        }
        return false;
    }

public:
    Matcher(const Graph& h, const Graph& t, const Graph& r)
        : host(h), tree(t), residual(r), n(h.size()) {}
    bool solve(std::vector<Entry>& used) {
        if (n>capacity) return false;
        Domains d{};
        for (int v=0;v<n;++v) {
            for (int w=0;w<v;++w) {
                if (tree[v]==tree[w]) olderTree[v] |= 1u<<w;
                if (residual[v]==residual[w]) olderResidual[v] |= 1u<<w;
            }
            for (int t=0;t<n;++t) for (int r=0;r<n;++r)
                if (std::popcount(host[v])==std::popcount(tree[t])+std::popcount(residual[r]))
                    d[v][t] |= 1u<<r;
        }
        unsigned mask=(1u<<n)-1;
        return search(d,mask,mask,mask,used);
    }
};

Graph half(int k, int n) {
    Graph g(n);
    for (int i=0;i<k;++i) for (int j=i+1;j<k;++j) if (i+j>=k-1) edge(g,i,j);
    return g;
}

int height(const Graph& t, int v, int p) {
    int h = 0;
    for (int w=0;w<int(t.size());++w)
        if (w!=p && adjacent(t,v,w)) h = std::max(h,1+height(t,w,v));
    return h;
}

// The certificate generator passes padded adjacency rows and receives two
// vertex maps. Isolated padding vertices are discarded by the caller.
extern "C" int split_graph(int n, unsigned* h, unsigned* t, unsigned* r,
                           int* treeMap, int* residualMap) {
    Graph host(h,h+n), tree(t,t+n), residual(r,r+n);
    std::vector<Entry> witness;
    if (!Matcher(host,tree,residual).solve(witness)) return 0;
    for (const auto& e : witness) {
        treeMap[e.tree] = e.host;
        residualMap[e.residual] = e.host;
    }
    return 1;
}

// For the first two obstructions an independent enumeration needs no
// isomorphism routine. The residual degree multiset is already decisive.
int examples() {
    for (int n : {7,8}) {
        Graph tree(n);
        for (int i=1;i<= (n==7 ? 4 : 6);++i) edge(tree,i-1,i);
        if (n==7) { edge(tree,3,5); edge(tree,1,6); }
        else edge(tree,3,7);
        auto host=half(n,n);
        auto target=half(n-2,n);
        auto degrees=[](const Graph& g) {
            std::vector<int> result;
            for (auto row:g) result.push_back(std::popcount(row));
            std::sort(result.begin(),result.end());
            return result;
        };
        auto expected=degrees(target);
        std::vector<int> labels(n);
        std::iota(labels.begin(),labels.end(),0);
        int fits=0,matches=0;
        do {
            auto left=host;
            bool valid=true;
            for (int a=0;a<n;++a) for (int b=a+1;b<n;++b) if (adjacent(tree,a,b)) {
                int u=labels[a],v=labels[b];
                if (!adjacent(left,u,v)) valid=false;
                left[u] &= ~(1u<<v); left[v] &= ~(1u<<u);
            }
            if (valid) { ++fits; matches += degrees(left)==expected; }
        } while (std::next_permutation(labels.begin(),labels.end()));
        std::cout << n << " vertices: " << fits << " placements, " << matches << " degree matches\n";
        if (matches) return 1;
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc==2 && std::string(argv[1])=="--examples") return examples();
    int limit = argc == 2 ? std::atoi(argv[1]) : 14;
    if (limit < 2 || limit > 20) return 1;
    std::map<std::string, Graph> trees{{"()",Graph(1)}};
    std::cout << "n trees failures caterpillar diam4 deg3 leaves3 leaves4 leaves5 (failures/total)\n";
    for (int n=2;n<=limit;++n) {
        trees = grow(trees);
        auto h = half(n,n), r = half(n-2,n);
        int total[7]{}, failed[7]{};
        for (const auto& [code,t] : trees) {
            int diam=0, leaves=0, delta=0;
            bool cat=true;
            for (int v=0;v<n;++v) {
                int d = std::popcount(t[v]);
                leaves += d==1;
                delta = std::max(delta,d);
                diam = std::max(diam,height(t,v,-1));
                int internal=0;
                for (int w=0;w<n;++w) if (adjacent(t,v,w) && std::popcount(t[w])>=2) ++internal;
                if (internal>2) cat=false;
            }
            bool classes[]{true,cat,diam<=4,delta<=3,leaves<=3,leaves<=4,leaves<=5};
            std::vector<Entry> used;
            bool fits=Matcher(h,t,r).solve(used);
            for (int c=0;c<7;++c) if (classes[c]) {
                ++total[c];
                if (!fits) {
                    if (!failed[c]) std::cerr << "order " << n << " class " << c << " first failure " << code << '\n';
                    ++failed[c];
                }
            }
        }
        std::cout << n << ' ' << total[0] << ' ' << failed[0];
        for (int c=1;c<7;++c) std::cout << ' ' << failed[c] << '/' << total[c];
        std::cout << std::endl;
    }
}
