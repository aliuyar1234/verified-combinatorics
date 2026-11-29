// Find diameter shortcuts on an induced path. The emitted table proposes
// moves. The Lean certificate generator independently covers every walk.
#include "forcing_graph.hpp"
#include <algorithm>
#include <iostream>
#include <map>
#include <string>

using Rows = std::vector<Mask>;
struct ShortcutSearch {
    bool clawFree;
    int stateLimit, branchLimit, visited = 0;
    std::map<Rows,std::pair<int,int>> moves;
    std::map<Rows,int> failedDepth;

    bool insert(Graph &g,int a,int b) const {
        if (a==b || (g.neg[a]&bit(b))) return false;
        if (g.pos[a]&bit(b)) return true;
        g.n=std::max({g.n,a+1,b+1});
        g.set(a,b,true);
        for (int length : {4,5,6,7,8,16,32}) {
            if (length>g.n) break;
            if (!clawFree && (length&(length-1))) continue;
            Path p{a};
            if (cycle(g,b,length,bit(a),p)) return false;
        }
        return true;
    }

    bool walks(const Graph &g,int u,int v,int remaining,std::vector<Graph> &open,int limit) const {
        if (u==v) open.push_back(g);
        else if (remaining==1) {
            Graph h=g;
            if (insert(h,u,v)) open.push_back(h);
        } else {
            for (int i=0;i<=g.n;++i) {
                Graph h=g;
                if (insert(h,u,i) && !walks(h,i,v,remaining-1,open,limit)) return false;
            }
        }
        return static_cast<int>(open.size())<=limit;
    }

    bool prove(const Graph &g,int depth) {
        if (++visited>stateLimit || g.n>60) return false;
        Rows key(g.pos.begin(),g.pos.begin()+g.n);
        if (moves.count(key)) return true;
        if (!depth || failedDepth[key]>=depth) return false;
        int from=-1,to=-1,limit=branchLimit;
        std::vector<Graph> best;
        for (int u=0;u<g.n && limit>=0;++u) {
            Mask near=bit(u);
            for (int d=0;d<4;++d)
                for (Mask layer=near;layer;layer&=layer-1) near|=g.pos[first(layer)];
            for (int v=u+1;v<g.n && limit>=0;++v) {
                if (near&bit(v)) continue;
                std::vector<Graph> open;
                if (walks(g,u,v,4,open,limit)) {
                    from=u; to=v; best=std::move(open);
                    limit=static_cast<int>(best.size())-1;
                }
            }
        }
        if (from>=0 && std::all_of(best.begin(),best.end(),[&](const Graph &h){return prove(h,depth-1);})) {
            moves[key]={from,to};
            return true;
        }
        failedDepth[key]=depth;
        return false;
    }
};
int main(int argc,char **argv) {
    if (argc!=6) {
        std::cerr<<"usage: diam4_search PATH_LENGTH DEPTH STATE_BUDGET BRANCH_LIMIT general|claw\n";
        return 2;
    }
    Graph g;
    g.n=std::stoi(argv[1]);
    std::string mode=argv[5];
    if (g.n<2 || g.n>60 || (mode!="general" && mode!="claw")) return 2;
    for (int i=0;i<g.n;++i) for (int j=i+1;j<g.n;++j) g.set(i,j,j==i+1);
    ShortcutSearch search{mode=="claw",std::stoi(argv[3]),std::stoi(argv[4])};
    if (!search.prove(g,std::stoi(argv[2]))) {
        std::cerr<<"unresolved after "<<search.visited<<" states\n";
        return 1;
    }
    for (const auto &[rows,move]:search.moves) {
        for (Mask row:rows) std::cout<<row<<" ";
        std::cout<<": "<<move.first<<" "<<move.second<<"\n";
    }
    std::cerr<<"closed with "<<search.moves.size()<<" diameter steps\n";
}
