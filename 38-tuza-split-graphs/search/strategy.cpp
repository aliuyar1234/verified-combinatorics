// Extract one strategy from a dominating winning table, starting at its root.
#include "game.hpp"
#include <map>
#include <compare>
#include <tuple>

struct Node {
    Mask h;
    int cap, first, second;
    auto operator<=>(const Node&) const = default;
};

struct Extractor : Checker {
    using Checker::Checker;
    std::map<Node,int> ids;
    std::map<Mask,int> permutation;
    std::map<Mask,Mask> coverMasks;
    int internal = 0;
    uint64_t inducedGroups = 0, distinctMoves = 0;

    int perm(Mask h) {
        if (permutation.contains(h)) return permutation.at(h);
        Mask c = canonical(h);
        for (unsigned i=0; i<relabel.size(); ++i) {
            auto &p=relabel[i];
            if ((p[0][h&255]|p[1][h>>8&255]|p[2][h>>16&255]|p[3][h>>24])==c)
                return permutation[h]=i;
        }
        throw std::logic_error("no permutation");
    }

    Mask vc(Mask h) {
        if (coverMasks.contains(h)) return coverMasks.at(h);
        int size=vertex_cover(h);
        for (Mask s=0; s<induced.size(); ++s)
            if (popcount(s)==size && !(h & induced[induced.size()-1-s])) return coverMasks[h]=s;
        throw std::logic_error("no vertex cover");
    }

    std::vector<Mask> packingWitness(Mask h) {
        std::vector<Mask> out;
        for (int need=pack(h); need; --need) {
            auto it=std::find_if(triangles.begin(),triangles.end(),[&](Mask t){
                return (t&h)==t && pack(h^t)==need-1;
            });
            if (it==triangles.end()) throw std::logic_error("missing triangle");
            out.push_back(*it);
            h ^= *it;
        }
        return out;
    }

    Mask terminalCover(Mask h) {
        Mask out=0;
        for (int need=tri_cover(h); need; --need) {
            Mask e=1;
            while (e<=full && (!(e&h) || tri_cover(h^e)!=need-1)) e<<=1;
            if (e>full) throw std::logic_error("missing terminal edge");
            out|=e;
            h^=e;
        }
        return out;
    }

    bool high(Mask h) { return 2*(m-popcount(h)+pack(h))>=m; }

    // Prefer saturated successors, then already extracted states, then small caps.
    using Choice = std::tuple<int,int,int,int,Mask,Node>;
    Choice choose(Node s, Mask j, int degree) {
        auto [it,fresh]=moves.try_emplace(j);
        if (fresh) matchings(j,induced.size()-1,0,it->second);
        Choice best{9,0,0,0,0,{}};
        for (auto a:it->second) {
            Mask h=canonical(s.h^a.edges);
            auto offer=[&](Node child, bool saturated) {
                Choice c{saturated ? 0 : 1, ids.contains(child) ? 0 : 1, child.cap,
                         -a.bases,a.edges,child};
                best=std::min(c,best);
            };
            if (high(h)) offer({h,0,0,0},true);
            else {
                int r=m-popcount(h);
                for (State t:table[h]) {
                    Node child{h,t.cap,2*r+t.debt,t.fixed};
                    if (child.cap>=degree && child.first>=s.first+a.bases+a.general &&
                        child.second>=s.second+a.cut) offer(child,false);
                }
            }
        }
        if (std::get<0>(best)==9) throw std::logic_error("no move");
        return best;
    }

    int visit(Node s) {
        if (ids.contains(s)) return ids.at(s);
        auto p=packingWitness(s.h);
        bool saturated=high(s.h);
        Mask cover=0;
        using Row=std::tuple<Mask,Mask,Mask,int,int>;
        std::map<Row,std::vector<Mask>> rows;
        if (!saturated) {
            ++internal;
            cover=terminalCover(s.h);
            int budget=2*(m-popcount(s.h)+int(p.size()));
            if (std::min(s.first+popcount(cover),s.second)>budget)
                throw std::logic_error("terminal cost exceeds packing budget");
            std::map<Mask,std::vector<Mask>> groups;
            for (Mask u=0;u<induced.size();++u)
                if (popcount(u)<=s.cap && (s.h & induced[u])) groups[s.h & induced[u]].push_back(u);
            inducedGroups+=groups.size();
            for (auto &[j,subsets]:groups) {
                int degree=0;
                for (Mask u:subsets) degree=std::max(degree,popcount(u));
                auto [sat,seen,cap,neg,mm,child]=choose(s,j,degree);
                Row move{mm,vc(j^mm),vc((j^mm)&cross),perm(s.h^mm),visit(child)};
                auto &us=rows[move];
                us.insert(us.end(),subsets.begin(),subsets.end());
                branches+=subsets.size();
            }
        }
        distinctMoves+=rows.size();
        int id=ids.size();
        ids.emplace(s,id);
        // Topological order: every child id precedes this record.
        std::cout<<"N "<<id<<' '<<s.h<<' '<<s.cap<<' '<<s.first<<' '<<s.second
                 <<' '<<cover<<' '<<p.size();
        for (Mask t:p) std::cout<<' '<<t;
        std::cout<<'\n';
        for (auto &[row,us]:rows) {
            auto [mm,a,b,perm,child]=row;
            std::cout<<"M "<<mm<<' '<<a<<' '<<b<<' '<<perm<<' '<<child;
            for (Mask u:us) std::cout<<' '<<u;
            std::cout<<'\n';
        }
        return id;
    }

    void run(const char *path) {
        std::ifstream in(path);
        if (!in) throw std::runtime_error("cannot open table");
        for (State s;in>>s.h;) {
            if (!(in>>s.cap>>s.debt>>s.fixed) || (s.h & ~full) || s.cap<0 || s.cap>k)
                throw std::runtime_error("invalid state");
            table[canonical(s.h)].push_back(s);
        }
        if (!in.eof()) throw std::runtime_error("invalid table");
        visit({full,k,0,m-popcount(cross)});
        std::cerr<<"k="<<k<<" internal="<<internal<<" saturated="<<ids.size()-internal
                 <<" subsets="<<branches<<" induced="<<inducedGroups<<" moves="<<distinctMoves<<'\n';
    }
};

int main(int argc,char **argv) {
    if (argc!=3) return 2;
    int k=std::stoi(argv[1]);
    if (k<0 || k>8) return 2;
    Extractor(k).run(argv[2]);
}
