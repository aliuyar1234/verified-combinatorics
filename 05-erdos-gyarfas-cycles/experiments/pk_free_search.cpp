// Emit Lean forcing trees for the step from P_(k-1)-free to P_k-free.
// A failed or interrupted search emits no certificate.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include "forcing_graph.hpp"

struct Search {
    int k, girth;
    uint64_t budget, nodes = 0, cycles = 0, paths = 0;
    int maxOrder = 0;
    std::ostringstream cert;

    // Among prospective induced paths choose one with few unknown chords.
    void path(const Graph &g, Mask used, int cost, Path &p, int &best, Path &found) {
        if (cost >= best) return;
        if (int(p.size()) == k) {
            best = cost;
            found = p;
            return;
        }
        int u = p.back();
        Mask earlier = used ^ bit(u);
        Mask next = g.pos[u] & ~used;
        while (next && best > cost) {
            int v = first(next);
            next &= next-1;
            if (g.pos[v] & earlier) continue;
            p.push_back(v);
            path(g,used|bit(v),cost+count(earlier & ~g.neg[v]),p,best,found);
            p.pop_back();
        }
    }
    // Count induced path prefixes ending at a candidate anchor. Each long
    // prefix constrains the same next neighbor, often in different ways.
    int pressure(const Graph &g, int u, Mask used, int len) {
        if (len == k-1) return 16;
        int weight = (len == k-2 ? 2 : 0);
        Mask earlier = used ^ bit(u), next = g.pos[u] & ~used;
        while (next && weight < 256) {
            int v = first(next);
            next &= next-1;
            if ((earlier & ~g.neg[v]) == 0)
                weight += pressure(g,v,used|bit(v),len+1);
        }
        return weight;
    }
    void emitPath(const Path &p) {
        cert << '[';
        for (size_t i=0; i<p.size(); ++i) cert << (i?",":"") << p[i];
        cert << "])";
    }
    void split(Graph g, int a, int b) {
        cert << "(.split " << a << ' ' << b << ' ';
        Graph yes = g;
        yes.set(a,b,true);
        visit(yes,a,b);
        cert << ' ';
        g.set(a,b,false);
        visit(g);
        cert << ')';
    }
    void visit(Graph g, int a=-1, int b=-1) {
        if (++nodes > budget) throw std::runtime_error("node budget");
        maxOrder = std::max(maxOrder,g.n);
        if (a >= 0) {
            for (int len=3;len<girth && len<=g.n;++len) {
                Path p{a};
                if (cycle(g,b,len,bit(a),p)) {
                    cert << "(.short ";
                    emitPath(p);
                    ++cycles;
                    return;
                }
            }
            for (int e=2; (1<<e)<=g.n; ++e) {
                Path p{a};
                if (cycle(g,b,1<<e,bit(a),p)) {
                    cert << "(.cycle " << e << ' ';
                    emitPath(p);
                    ++cycles;
                    return;
                }
            }
        }
        Path found;
        int best = k*k;
        if (g.n >= k) for (int u=g.n-1; u>=0 && best; --u) {
            Path p{u};
            path(g,bit(u),0,p,best,found);
        }
        if (!found.empty()) {
            if (!best) {
                cert << "(.path ";
                emitPath(found);
                ++paths;
                return;
            }
            for (int i=0; i<k; ++i) for (int j=i+2; j<k; ++j) {
                int u=found[i], v=found[j];
                if (!(g.neg[u] & bit(v))) { split(g,u,v); return; }
            }
        }
        int anchor = -1, score = -10000;
        for (int u=g.n-1; u>=0; --u) {
            if (count(g.pos[u])>=3) continue;
            int unknown=count(g.vertices() & ~(g.pos[u]|g.neg[u]|bit(u)));
            int priority=pressure(g,u,bit(u),1)*8 - unknown;
            if (priority > score) { score=priority; anchor=u; }
        }
        if (anchor<0) throw std::runtime_error("saturated graph; inspect candidate");
        Mask candidates = g.vertices() & ~(g.neg[anchor]|bit(anchor));
        if (count(candidates)>2) {
            split(g,anchor,first(candidates & ~g.pos[anchor]));
            return;
        }
        if (g.n==63) throw std::runtime_error("vertex budget");
        cert << "(.grow " << anchor << ' ';
        g.set(anchor,g.n++,true);
        visit(g);
        cert << ')';
    }
};

int main(int argc, char **argv) {
    if (argc!=3 && argc!=4) { std::cerr << "usage: pk_free_search K NODE_BUDGET [GIRTH]\n"; return 2; }
    int k=std::stoi(argv[1]);
    if (k<2 || k>62) return 2;
    int girth=argc==4 ? std::stoi(argv[3]) : 0;
    if (girth && (girth<3 || girth>k)) return 2;
    Search search{k,girth,std::stoull(argv[2])};
    Graph start;
    start.n=girth ? girth : k-1;
    for (int i=0; i<start.n; ++i) for (int j=i+1; j<start.n; ++j)
        start.set(i,j,j==i+1 || (girth && i==0 && j==girth-1));
    try { search.visit(start); }
    catch (const std::exception &e) {
        std::cerr << "k=" << k << " incomplete: " << e.what() << ", nodes=" << search.nodes << '\n';
        return 1;
    }
    std::cerr << "k=" << k << " nodes=" << search.nodes << " cycles=" << search.cycles
              << " paths=" << search.paths << " maxOrder=" << search.maxOrder << '\n';
    std::cout << search.cert.str() << '\n';
}
