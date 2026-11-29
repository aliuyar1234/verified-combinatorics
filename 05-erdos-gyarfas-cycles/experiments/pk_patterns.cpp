// Learn obstructions consisting of an induced P_(k-1) and an endpoint neighbor.
// Each use records an injective embedding into the current graph.
#include "forcing_graph.hpp"
#include <algorithm>
#include <iostream>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <unordered_map>

using Text = std::string;
static Text vertices(const Path &p) {
    Text s="[";
    for (size_t i=0;i<p.size();++i) s+=(i?",":"")+std::to_string(p[i]);
    return s+"]";
}
struct Patterns {
    int k;
    struct Trie {
        std::unordered_map<Mask,int> next;
        int proof=-1;
    };
    std::vector<Trie> trie{1};
    int lemmas=0;
    struct Cube { Mask yes,no; int id; };
    std::vector<Cube> cubes;
    bool learnCubes=false;
    static Path identity(int n) {
        Path p;for (int i=0;i<n;++i) p.push_back(i);return p;
    }
    Graph partial(Mask yes,Mask no) const {
        Graph g=initial(yes);
        int w=k-1;
        for (int i=0;i<w;++i) if (!((yes|no)&bit(i))) {
            g.neg[i]&=~bit(w);
            g.neg[w]&=~bit(i);
        }
        return g;
    }
    int cubeId(Mask pos,Mask neg) const {
        for (auto c:cubes) if ((c.yes&pos)==c.yes && (c.no&neg)==c.no) return c.id;
        return -1;
    }
    void saveCube(Mask yes,Mask no,const Text &proof) {
        int id=++lemmas;
        cubes.push_back({yes,no,id});
        std::cout<<id<<' '<<k<<" partial "<<yes<<' '<<no<<' '<<proof<<'\n';
    }
    Text cubeTree(Graph g) const {
        int w=k-1;
        Mask yes=g.pos[w],no=g.neg[w];
        for (Mask ns=yes;ns;ns&=ns-1) {
            auto cycle=cyclic(g,w,first(ns));if (!cycle.empty()) return cycle;
        }
        if (auto prior=match(g); !prior.empty()) return prior;
        Mask unknown=(bit(w)-1)&~(yes|no);
        if (!unknown) return {};
        int i=first(unknown);
        Graph h=g;h.set(w,i,true);
        auto y=cubeTree(h);if (y.empty()) return {};
        g.set(w,i,false);
        auto n=cubeTree(g);if (n.empty()) return {};
        return "(.split "+std::to_string(w)+" "+std::to_string(i)+" "+y+" "+n+")";
    }
    void deriveCubes(const std::vector<Mask> &pending) {
        if (!learnCubes) return;
        Mask end=bit(k-1);
        for (int budget=1;budget<=3;++budget) for (Mask yes=1;yes<end;yes+=2) {
            if (count(yes)-1>budget) continue;
            for (Mask no=0;no<end;no+=2) {
                if ((yes&no) || count(yes|no)-1!=budget || cubeId(yes,no)>=0) continue;
                bool live=false;
                for (Mask m:pending) if ((m&yes)==yes && !(m&no)) {live=true;break;}
                if (live) continue;
                auto proof=cubeTree(partial(yes,no));
                if (!proof.empty()) saveCube(yes,no,proof);
            }
        }
    }

    static Mask contacts(const Graph &g,int w,const Path &p) {
        Mask m=0;
        for (size_t i=0;i<p.size();++i) if (g.pos[w]&bit(p[i])) m |= bit(i);
        return m;
    }
    Text use(int id,const Path &p) const {
        return "(.pattern "+std::to_string(id)+" "+vertices(p)+")";
    }
    Text store(const Graph &g,const Text &proof) {
        int t=0;
        Path labels;
        for (int i=0;i<g.n;++i) {
            if (i>=k-1) {
                Mask mask=g.pos[i] & (bit(i)-1);
                auto it=trie[t].next.find(mask);
                if (it==trie[t].next.end()) {
                    int next=trie.size();
                    trie[t].next.emplace(mask,next);
                    trie.emplace_back();
                    t=next;
                } else t=it->second;
            }
            labels.push_back(i);
        }
        if (trie[t].proof<0) {
            trie[t].proof=++lemmas;
            std::cout<<lemmas<<' '<<g.n;
            for (int i=k-1;i<g.n;++i) std::cout<<' '<<(g.pos[i] & (bit(i)-1));
            std::cout<<' '<<proof<<'\n';
        }
        return use(trie[t].proof,labels);
    }
    Text extensionMatch(const Graph &g,Path &p,Mask used,int t) const {
        if (trie[t].proof>=0) return use(trie[t].proof,p);
        if (trie[t].next.empty() && t!=0) return {};
        Mask candidates=(t==0 ? g.pos[p.front()] : g.vertices()) & ~used;
        while (candidates) {
            int w=first(candidates);
            candidates &= candidates-1;
            if (t==0 && !cubes.empty()) {
                Mask yes=contacts(g,w,p), no=0;
                for (size_t i=0;i<p.size();++i) if (g.neg[w]&bit(p[i])) no|=bit(i);
                if (int id=cubeId(yes,no); id>=0) {
                    Path q=p;q.push_back(w);return use(id,q);
                }
            }
            if (used & ~(g.pos[w]|g.neg[w])) continue;
            Mask pattern=contacts(g,w,p);
            if (t==0 && pattern==1) {
                Path q=p; q.insert(q.begin(),w);
                return "(.path "+vertices(q)+")";
            }
            auto it=trie[t].next.find(pattern);
            if (it!=trie[t].next.end()) {
                p.push_back(w);
                auto proof=extensionMatch(g,p,used|bit(w),it->second);
                p.pop_back();
                if (!proof.empty()) return proof;
            }
        }
        return {};
    }
    uint64_t visits=0, cap;
    bool interrupted=false, guided=false;

    struct Conflicts {
        const Graph &old;
        std::unordered_map<int,Path> paths;
        const Path &get(int i,int j) {
            if (j<i) std::swap(i,j);
            int key=i*64+j;
            auto [entry,fresh]=paths.try_emplace(key);
            if (fresh) for (int len=4;len<=old.n+1;len*=2) {
                Path p{i};
                if (cycle(old,j,len-1,bit(i),p)) {entry->second=std::move(p);break;}
            }
            return entry->second;
        }
    };

    Graph initial(Mask pattern) const {
        Graph g;
        g.n=k;
        for (int i=0;i<k-1;++i) for (int j=i+1;j<k;++j)
            g.set(i,j,j==k-1 ? bool(pattern&bit(i)) : j==i+1);
        return g;
    }
    Text cyclic(const Graph &g,int a,int b) const {
        for (int len=4;len<=g.n;len*=2) {
            Path p{a};
            if (cycle(g,b,len,bit(a),p))
                return "(.cycle "+std::to_string(first(len))+" "+vertices(p)+")";
        }
        return {};
    }
    Text findPattern(const Graph &g,Path &p,Mask used) const {
        if (int(p.size())==k-1) return extensionMatch(g,p,used,0);
        int v=p.back();
        Mask old=used^bit(v), next=g.pos[v]&~used;
        while (next) {
            int w=first(next);
            next &= next-1;
            if (old & ~g.neg[w]) continue;
            p.push_back(w);
            auto leaf=findPattern(g,p,used|bit(w));
            p.pop_back();
            if (!leaf.empty()) return leaf;
        }
        return {};
    }
    Text match(const Graph &g) const {
        for (int i=g.n-1;i>=0;--i) {
            Path p{i};
            auto leaf=findPattern(g,p,bit(i));
            if (!leaf.empty()) return leaf;
        }
        return {};
    }
    struct Alternative { Graph graph; int order; };
    struct Branch {
        int a=-1,b=-1,yes=-1,no=-1,child=-1;
        Text terminal;
    };
    struct Plan {
        int anchor;
        std::vector<Branch> nodes;
        std::vector<Alternative> open;
        Text show(int i,const std::vector<Text> &sub) const {
            const auto &b=nodes[i];
            if (b.child>=0) return sub[b.child];
            if (!b.terminal.empty()) return b.terminal;
            return "(.split "+std::to_string(b.a)+" "+std::to_string(b.b)+" "
                +show(b.yes,sub)+" "+show(b.no,sub)+")";
        }
    };

    // A new vertex with too many compatible placements gives a poor pivot.
    // The limit only discards a move; no omitted branches can enter a proof.
    bool expand(Plan &plan,Graph g,int at,int a,int b,int limit,Conflicts &conflicts) {
        if (++visits>cap) { interrupted=true; return false; }
        auto leaf=a<0 ? Text{} : cyclic(g,a,b);
        if (leaf.empty()) leaf=match(g);
        if (!leaf.empty()) { plan.nodes[at].terminal=std::move(leaf); return true; }
        int w=g.n-1;
        Mask todo=(bit(w)-1)&~(g.pos[w]|g.neg[w]);
        if (!todo) {
            if (int(plan.open.size())==limit) return false;
            plan.nodes[at].child=plan.open.size();
            plan.open.push_back({g,at});
            return true;
        }
        if (guided) {
            // A path of length 2^e-2 between two old neighbors closes a
            // 2^e-cycle through w. Eliminate every such pair before branching.
            for (Mask choices=todo;choices;choices&=choices-1) {
                int v=first(choices);
                for (Mask ns=g.pos[w];ns;ns&=ns-1) {
                    const Path &p=conflicts.get(v,first(ns));
                    if (p.empty()) continue;
                    Path q=p; q.push_back(w);
                    int y=plan.nodes.size(), n=y+1;
                    plan.nodes[at]={w,v,y,n};
                    plan.nodes.resize(n+1);
                    plan.nodes[y].terminal="(.cycle "+std::to_string(first(q.size()))+" "+vertices(q)+")";
                    g.set(w,v,false);
                    todo ^= bit(v);
                    at=n;
                    break;
                }
            }
            auto terminal=match(g);
            if (!terminal.empty()) {plan.nodes[at].terminal=std::move(terminal);return true;}
            if (!todo) {
                if (int(plan.open.size())==limit) return false;
                plan.nodes[at].child=plan.open.size();
                plan.open.push_back({g,at});
                return true;
            }
        }
        int v=first(todo);
        int y=plan.nodes.size(), n=y+1;
        plan.nodes[at]={w,v,y,n};
        plan.nodes.resize(n+1);
        auto yes=g; yes.set(w,v,true);
        if (!expand(plan,yes,y,w,v,limit,conflicts)) return false;
        g.set(w,v,false);
        return expand(plan,g,n,-1,-1,limit,conflicts);
    }
    Text search(const Graph &g,int depth) {
        if (interrupted) return {};
        if (auto already=match(g); !already.empty()) return already;
        if (!depth || g.n>=63) return {};
        Conflicts conflicts{g};
        std::vector<Plan> plans;
        for (int u=g.n-1;u>=0;--u) {
            if (count(g.pos[u])>=3) continue;
            Graph h=g; h.set(u,h.n++,true);
            Plan p{u}; p.nodes.resize(1);
            if (expand(p,h,0,-1,-1,depth==1 ? 0 : 8,conflicts)) {
                if (p.open.empty())
                    return store(g,"(.grow "+std::to_string(u)+" "+p.show(0,{})+")");
                plans.push_back(std::move(p));
            }
            if (interrupted) return {};
        }
        std::stable_sort(plans.begin(),plans.end(),[](const Plan &a,const Plan &b){
            return std::make_pair(a.open.size(),a.nodes.size())<std::make_pair(b.open.size(),b.nodes.size());
        });
        for (auto &p:plans) {
            std::vector<Text> sub;
            for (auto &branch:p.open) {
                auto proof=search(branch.graph,depth-1);
                if (proof.empty()) break;
                sub.push_back(std::move(proof));
            }
            if (sub.size()==p.open.size())
                return store(g,"(.grow "+std::to_string(p.anchor)+" "+p.show(0,sub)+")");
            if (interrupted) return {};
        }
        return {};
    }
    // Resume a discovery run from already emitted proof data. The Lean
    // generator verifies the transitive closure of the final root again.
    void resume(const char *file) {
        std::ifstream in(file);
        if (!in) throw std::runtime_error("cannot open pattern checkpoint");
        Text line;
        while (std::getline(in,line)) {
            std::istringstream row(line);
            int id=0,n=0;
            if (!(row>>id>>n) || !id || n<k || n>63) throw std::runtime_error("invalid pattern header");
            row>>std::ws;
            if (row.peek()=='p') {
                Text tag, proof; Mask yes,no;row>>tag>>yes>>no;std::getline(row,proof);
                saveCube(yes,no,proof.substr(1));
                if (id!=lemmas) throw std::runtime_error("invalid partial proof order");
                continue;
            }
            Graph g=initial(0); g.n=n;
            for (int i=k-1;i<n;++i) {
                Mask m;
                if (!(row>>m)) throw std::runtime_error("missing mask");
                g.pos[i]=m;
            }
            Text proof; std::getline(row,proof);
            if (proof.size()<2 || proof.front()!=' ') throw std::runtime_error("missing proof");
            store(g,proof.substr(1));
            if (id!=lemmas) throw std::runtime_error("invalid proof order");
        }
    }
    bool fullFallback=false, originalOrder=false, twoNeighbors=false, rankPaths=false;
    Text full(const Graph &g) {
        if (interrupted || g.n>=63) return {};
        if (auto prior=match(g); !prior.empty()) return prior;
        Conflicts conflicts{g};
        Plan best{-1};
        int limit=256;
        std::vector<int> order;
        for (int i=g.n-1;i>=0;--i) if (count(g.pos[i])<3) order.push_back(i);
        std::vector<int> dist(g.n,-1);
        if (rankPaths) {
            // A deficient vertex ending a long induced path has few possible
            // new neighbors. On ties prefer the move with fewer open branches.
            std::vector<int> frequency(g.n);
            auto visit = [&](auto &&self,int v,Mask used,int length) -> void {
                if (length>dist[v]) { dist[v]=length; frequency[v]=0; }
                if (length==dist[v]) ++frequency[v];
                if (length==k-1) return;
                Mask old=used^bit(v);
                for (Mask ns=g.pos[v]&~used;ns;ns&=ns-1) {
                    int w=first(ns);
                    if (!(old&~g.neg[w])) self(self,w,used|bit(w),length+1);
                }
            };
            visit(visit,k-2,bit(k-2),1);
            std::stable_sort(order.begin(),order.end(),[&](int a,int b){
                return std::pair(dist[a],frequency[a])>std::pair(dist[b],frequency[b]);
            });
        } else if (twoNeighbors) {
            // Extend the side of the path where the two neighbors were forced.
            // Growing degree-two vertices in the middle can fill a large ball
            // without increasing the length of the induced paths at this end.
            dist[k-2]=0;
            Path queue{k-2};
            for (size_t j=0;j<queue.size();++j) {
                int a=queue[j];
                for (Mask m=g.pos[a];m;m&=m-1) {
                    int b=first(m);
                    if (dist[b]<0) { dist[b]=dist[a]+1; queue.push_back(b); }
                }
            }
            std::stable_sort(order.begin(),order.end(),[&](int a,int b){return dist[a]>dist[b];});
        }
        for (int u:order) {
            if (rankPaths && best.anchor>=0 && dist[u]<dist[best.anchor]) break;
            if (twoNeighbors && g.n==k && u!=0) continue;
            Plan p{u};p.nodes.resize(1);
            Graph h=g;h.set(u,h.n++,true);
            if (expand(p,h,0,-1,-1,limit,conflicts)) {
                if (best.anchor<0 || p.open.size()<best.open.size() ||
                        (p.open.size()==best.open.size() && p.nodes.size()<best.nodes.size())) {
                    best=std::move(p);
                    limit=best.open.size();
                    if (!limit || (twoNeighbors && !rankPaths)) break;
                }
            }
            if (interrupted) return {};
        }
        if (best.anchor<0) return {};
        std::vector<Text> sub;
        for (auto &child:best.open) {
            Text proof=full(child.graph);
            if (proof.empty()) return {};
            sub.push_back(std::move(proof));
        }
        return store(g,"(.grow "+std::to_string(best.anchor)+" "+best.show(0,sub)+")");
    }
    void run(int depthLimit) {
        std::vector<Mask> pending;
        for (Mask m=1;m<bit(k-1);m+=2) {
            Graph g=initial(m);
            Text terminal;
            for (int i=0;i<k-1 && terminal.empty();++i)
                if (m&bit(i)) terminal=cyclic(g,i,k-1);
            if (terminal.empty()) terminal=match(g);
            if (terminal.empty()) pending.push_back(m);
        }
        std::cerr<<"k="<<k<<" initial nonterminal patterns="<<pending.size()<<'\n';
        deriveCubes(pending);
        for (int depth=1;depth<=depthLimit && !pending.empty();++depth) {
            bool progress=true;
            while (progress && !pending.empty()) {
                progress=false;
                std::vector<Mask> left;
                for (Mask m:pending) {
                    visits=0; interrupted=false;
                    auto g=initial(m);
                    Text proof=match(g);
                    if (proof.empty()) proof=search(g,depth);
                    if (proof.empty()) left.push_back(m);
                    else {
                        store(g,proof);
                        progress=true;
                    }
                }
                pending.swap(left);
                if (progress) deriveCubes(pending);
            }
            std::cerr<<"k="<<k<<" depth="<<depth<<" lemmas="<<lemmas<<" remaining="<<pending.size()<<'\n';
        }
        if (fullFallback && !pending.empty()) {
            if (!originalOrder) std::stable_sort(pending.begin(),pending.end(),[](Mask a,Mask b){
                return count(a)>count(b) || (count(a)==count(b) && a>b);
            });
            std::vector<Mask> left;
            for (Mask m:pending) {
                visits=0;
                auto g=initial(m);
                interrupted=false;
                Text proof=full(g);
                if (proof.empty()) left.push_back(m);
                else store(g,proof);
            }
            pending.swap(left);
            std::cerr<<"k="<<k<<" after full extension search remaining="<<pending.size()<<'\n';
        }
        if (!pending.empty()) {
            std::cerr<<"unresolved masks";
            for (auto m:pending) std::cerr<<' '<<m;
            std::cerr<<'\n';
            throw std::runtime_error("unresolved endpoint patterns");
        }
        Graph root;
        root.n=k-1;
        for (int i=0;i<root.n;++i) for (int j=i+1;j<root.n;++j) root.set(i,j,j==i+1);
        Graph old=root;
        Conflicts conflicts{old};
        root.set(0,root.n++,true);
        Plan p{0}; p.nodes.resize(1);
        visits=0;interrupted=false;
        if (!expand(p,root,0,-1,-1,0,conflicts)) throw std::runtime_error("root did not close");
        std::cout<<0<<' '<<k-1<<" (.grow 0 "<<p.show(0,{})<<")\n";
    }
};
int main(int argc,char **argv) {
    if (argc<4 || argc>6) {
        std::cerr<<"usage: pk_patterns K DEPTH PER_PATTERN_BUDGET [guided|full|full-ascending|pair|pair-path [SEED]]\n";
        return 2;
    }
    int k=std::stoi(argv[1]);
    if (k<3 || k>17) return 2;
    Patterns p{k};
    if (argc>=5) {
        std::string mode=argv[4];
        if (mode!="guided" && mode!="full" && mode!="full-ascending" && mode!="pair" && mode!="pair-path") return 2;
        p.rankPaths=mode=="pair-path";
        p.twoNeighbors=mode=="pair" || p.rankPaths;
        p.guided=true;
        p.fullFallback=mode!="guided";
        p.originalOrder=mode=="full-ascending";
        p.learnCubes=p.fullFallback;
    }
    p.cap=std::stoull(argv[3]);
    try {
        if (argc==6) p.resume(argv[5]);
        p.run(std::stoi(argv[2]));
    } catch (const std::exception &e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
