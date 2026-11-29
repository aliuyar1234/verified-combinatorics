// Bounded search for an exhaustive positive-edge forcing tree above a seed cycle.
#include "forcing_graph.hpp"
#include <algorithm>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_set>

struct Move {
    int u,v; // v=-1 asks for a neighbor, otherwise a diameter witness.
    std::vector<Path> alternatives;
    std::vector<Graph> open;
    std::vector<Path> witnesses;
};

struct Search {
    int girth, diameter;
    bool bipartite;
    uint64_t budget, work=0;
    std::unordered_set<std::string> failed;
    Move expand(const Graph &g,int u,int v) {
        Move m{u,v};
        auto add = [&](Path p) {
            Graph h=g;
            Path witness;
            for (size_t i=1;i<p.size();++i) {
                int a=p[i-1], b=p[i];
                h.n=std::max({h.n,a+1,b+1});
                if (h.pos[a]&bit(b)) continue;
                h.set(a,b,true);
                for (int len=3;len<=h.n;++len) {
                    bool power=len>=4 && !(len&(len-1));
                    if (len>=girth && !power && !(bipartite && len%2)) continue;
                    Path w{a};
                    if (cycle(h,b,len,bit(a),w)) { witness=w; break; }
                }
                if (!witness.empty()) break;
            }
            if (witness.empty()) m.open.push_back(h);
            m.alternatives.push_back(std::move(p));
            m.witnesses.push_back(std::move(witness));
        };
        if (v<0) {
            for (int i=0;i<=g.n;++i)
                if (i!=u && !(g.pos[u]&bit(i))) add({u,i});
        } else {
            add({u,v});
            for (int i=0;i<=g.n;++i) if (i!=u && i!=v) {
                add({u,i,v});
                for (int j=0;j<=g.n+(i==g.n);++j)
                    if (j!=u && j!=v && j!=i) {
                        add({u,i,j,v});
                        if (diameter==4) {
                            int next=std::max({g.n,i+1,j+1});
                            for (int t=0;t<=next;++t)
                                if (t!=u && t!=v && t!=i && t!=j) add({u,i,j,t,v});
                        }
                    }
            }
        }
        return m;
    }
    Mask withinDiameter(const Graph &g,int u) {
        Mask seen=bit(u), level=seen;
        for (int d=0;d<diameter;++d) {
            Mask next=0;
            while (level) { next|=g.pos[first(level)]; level&=level-1; }
            level=next & ~seen;
            seen |= level;
        }
        return seen;
    }
    static void printPath(std::ostream &s,const Path &p) {
        for (int x:p) s << ' ' << x;
        s << '\n';
    }
    // Isomorphism-invariant negative cache. A color collision can skip a
    // promising search state, but only fully expanded trees are returned.
    static std::string fingerprint(const Graph &g,int depth) {
        std::array<uint64_t,64> colors{}, updated{}, neighbors{};
        for (int i=0;i<g.n;++i) colors[i]=count(g.pos[i])+1;
        for (int pass=0;pass<4;++pass) {
            for (int i=0;i<g.n;++i) {
                Mask adjacent=g.pos[i];
                int degree=0;
                while (adjacent) {
                    neighbors[degree++]=colors[first(adjacent)];
                    adjacent &= adjacent-1;
                }
                std::sort(neighbors.begin(),neighbors.begin()+degree);
                uint64_t h=colors[i];
                for (int j=0;j<degree;++j) h=(h ^ neighbors[j])*1099511628211ULL;
                updated[i]=h;
            }
            colors=updated;
        }
        std::sort(colors.begin(),colors.begin()+g.n);
        std::string key(reinterpret_cast<const char*>(colors.data()),g.n*sizeof(uint64_t));
        key.push_back(char(depth));
        return key;
    }
    bool prove(const Graph &g,int depth,std::ostream &out) {
        if (++work>budget) throw std::runtime_error("state budget");
        if (!depth || g.n+diameter-1>=64) return false;
        std::string key=fingerprint(g,depth);
        if (failed.count(key)) return false;
        std::vector<Move> moves;
        for (int u=0;u<g.n;++u) {
            if (count(g.pos[u])<3) moves.push_back(expand(g,u,-1));
            Mask near=withinDiameter(g,u);
            for (int v=u+1;v<g.n;++v)
                if (!(near&bit(v))) moves.push_back(expand(g,u,v));
        }
        std::stable_sort(moves.begin(),moves.end(),[](const Move &a,const Move &b){
            return std::make_pair(a.open.size(),a.alternatives.size()) <
                   std::make_pair(b.open.size(),b.alternatives.size());
        });
        for (auto &m:moves) {
            // Try the fresh alternatives first. An open child invalidates this move.
            std::vector<std::string> children(m.open.size());
            bool closed=true;
            for (size_t i=m.open.size(); i--;) {
                std::ostringstream child;
                if (!prove(m.open[i],depth-1,child)) { closed=false; break; }
                children[i]=child.str();
            }
            if (!closed) continue;
            out << (m.v<0?"neighbor ":"diam ") << m.u << ' ' << m.v << '\n';
            size_t j=0;
            for (size_t i=0;i<m.alternatives.size();++i) {
                out << "case"; printPath(out,m.alternatives[i]);
                if (m.witnesses[i].empty()) out << children[j++];
                else { out << "cycle"; printPath(out,m.witnesses[i]); }
            }
            return true;
        }
        failed.insert(std::move(key));
        return false;
    }
};

int main(int argc,char **argv) {
    if (argc<4 || argc>7) { std::cerr<<"usage: diam3_search SEED_LENGTH DEPTH STATE_BUDGET [GIRTH_LOWER_BOUND [DIAMETER [bipartite]]]\n"; return 2; }
    Graph g;
    g.n=std::stoi(argv[1]);
    int depth=std::stoi(argv[2]);
    if (g.n<3 || g.n>9 || depth<1 || depth>60) return 2;
    for (int i=0;i<g.n;++i) g.set(i,(i+1)%g.n,true);
    int girth=argc>=5 ? std::stoi(argv[4]) : 3;
    if (girth<3 || girth>g.n) return 2;
    int diameter=argc>=6 ? std::stoi(argv[5]) : 3;
    if (diameter!=3 && diameter!=4) return 2;
    std::string mode=argc==7 ? argv[6] : "";
    if (!mode.empty() && mode!="bipartite") return 2;
    Search s{girth,diameter,mode=="bipartite",std::stoull(argv[3])};
    try {
        if (s.prove(g,depth,std::cout)) { std::cerr<<"closed in "<<s.work<<" states\n"; return 0; }
        std::cerr<<"no tree found at depth "<<depth;
    } catch (const std::exception &e) { std::cerr<<e.what(); }
    std::cerr<<" for seed "<<g.n<<" after "<<s.work<<" states\n";
    return 1;
}
