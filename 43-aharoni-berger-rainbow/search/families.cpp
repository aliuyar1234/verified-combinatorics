// Build with: c++ -O3 -std=c++17 search/families.cpp -o tmp/families
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = uint64_t;
using Edge = std::pair<int,int>;
using Row = std::vector<Edge>;
using Family = std::vector<Row>;
Mask bit(int i) { return Mask(1) << i; }

bool rainbow(const Family& f, size_t i=0, Mask left=0, Mask right=0) {
    if (i == f.size()) return true;
    for (auto [x,y] : f[i]) {
        if (!(left & bit(x)) && !(right & bit(y)) &&
            rainbow(f,i+1,left|bit(x),right|bit(y))) return true;
    }
    return false;
}

bool is_simple(const Family& f) {
    std::array<Mask,64> old{};
    for (const auto& row : f) for (auto [x,y] : row) {
        if (old[x]&bit(y)) return false;
        old[x] |= bit(y);
    }
    return true;
}

void check(const Family& f, bool expected) {
    for (const auto& row : f) {
        Mask l=0,r=0;
        for (auto [x,y] : row) {
            if ((l&bit(x)) || (r&bit(y))) throw std::logic_error("non-matching color");
            l |= bit(x); r |= bit(y);
        }
    }
    if (rainbow(f) != expected) {
        for (const auto& row : f) {
            for (auto [x,y] : row) std::cerr << x << ',' << y << ' ';
            std::cerr << '\n';
        }
        throw std::runtime_error("unexpected rainbow decision");
    }
}

// A graph whose last row and column represent arbitrarily many unused labels.
// m copies of each suffice for deciding whether m disjoint edges can be chosen.
bool rect_matching(const std::vector<Mask>& expanded,int m,Row* witness=nullptr);

bool has_m_matching(const std::vector<Mask>& rows, int R, int m) {
    std::vector<Mask> expanded = rows;
    int L = (int)rows.size()-1;
    expanded.resize(L+m,rows.back());
    Mask fresh = ((bit(m)-1)<<R);
    for (auto& r : expanded) if (r&bit(R)) r |= fresh;
    return rect_matching(expanded,m);
}

bool rect_matching(const std::vector<Mask>& expanded,int m,Row* witness) {
    std::array<int,64> owner;
    owner.fill(-1);
    auto augment = [&](auto&& self, int l, Mask& seen) -> bool {
        for (Mask a=expanded[l]&~seen; a; a &= a-1) {
            int r=__builtin_ctzll(a);
            if (seen&bit(r)) continue;
            seen |= bit(r);
            if (owner[r]<0 || self(self,owner[r],seen)) {owner[r]=l; return true;}
        }
        return false;
    };
    int size=0;
    for (int l=0; l<(int)expanded.size(); ++l) {
        Mask seen=0;
        if (augment(augment,l,seen) && ++size==m) {
            if(witness) for(int r=0;r<64;++r)
                if(owner[r]>=0) witness->push_back({owner[r],r});
            return true;
        }
    }
    return false;
}

struct Board {int L=0,R=0;};
Board board(const Family& f) {
    Board b;
    for (const auto& row:f) for (auto [x,y]:row) {
        b.L=std::max(b.L,x+1); b.R=std::max(b.R,y+1);
    }
    return b;
}

// Could there be a final color of size m which blocks every completion of
// 'prefix' and the fixed penultimate edge (x,y)? Enumerate bad final edges.
bool blocks_edge(const Family& prefix, int x,int y,Board b,int m) {
    b.L=std::max(b.L,x+1); b.R=std::max(b.R,y+1);
    std::vector<Mask> bad(b.L+1);
    for (int u=0;u<=b.L;++u) for (int v=0;v<=b.R;++v) {
        if (x==u || y==v || !rainbow(prefix,0,bit(x)|bit(u),bit(y)|bit(v)))
            bad[u]|=bit(v);
    }
    return has_m_matching(bad,b.R,m);
}

// For the remaining prefixes enumerate penultimate matchings exactly. Any
// two additional colors use at most 2m new labels on either side in total.
// Simultaneous relabeling of new vertices lets the penultimate row use its
// new left and right labels in encounter order. The final row is arbitrary.
bool finish_two(const Family& f,Board b,int m,const std::vector<Mask>& viable,Family& counter) {
    int L=b.L+2*m, R=b.R+2*m;
    std::vector<std::vector<Mask>> incompatible((b.L+m)*(b.R+m));
    for (int x=0;x<b.L+m;++x) for(int y=0;y<b.R+m;++y) {
        if(!(viable[std::min(x,b.L)] & bit(std::min(y,b.R)))) continue;
        auto& rows=incompatible[x*(b.R+m)+y];
        rows.resize(L);
        for(int u=0;u<L;++u) for(int v=0;v<R;++v) {
            if(x==u || y==v || !rainbow(f,0,bit(x)|bit(u),bit(y)|bit(v)))
                rows[u] |= bit(v);
        }
    }
    Row current;
    auto rec=[&](auto&& self,int xmin,int fresh_left,int fresh_right,Mask used,
                 const std::vector<Mask>& remaining)->bool {
        if((int)current.size()==m) {
            counter=f;
            counter.push_back(current);
            Row final;
            if(!rect_matching(remaining,m,&final)) throw std::logic_error("lost witness");
            counter.push_back(final);
            check(counter,false);
            return true;
        }
        for(int x=xmin;x<=fresh_left && x<b.L+m;++x) {
            for(int y=0;y<=fresh_right && y<b.R+m;++y) {
                if(used&bit(y)) continue;
                const auto& bad=incompatible[x*(b.R+m)+y];
                if(bad.empty()) continue;
                auto next=remaining;
                for(int i=0;i<L;++i) next[i]&=bad[i];
                if(!rect_matching(next,m)) continue;
                current.push_back({x,y});
                if(self(self,x+1,fresh_left+(x==fresh_left),
                        fresh_right+(y==fresh_right),used|bit(y),next)) return true;
                current.pop_back();
            }
        }
        return false;
    };
    return rec(rec,0,b.L,b.R,0,std::vector<Mask>(L,bit(R)-1));
}

struct Stats {long long count=0,resolved=0;};
void two_free(const Family& prefix, int m, Stats& s) {
    Board b=board(prefix);
    std::vector<Mask> bad(b.L+1);
    for (int x=0;x<=b.L;++x) for (int y=0;y<=b.R;++y)
        if (blocks_edge(prefix,x,y,b,m)) bad[x]|=bit(y);
    ++s.count;
    if (!has_m_matching(bad,b.R,m)) {++s.resolved;return;}
    Family counter;
    if(finish_two(prefix,b,m,bad,counter)) {
        for(const Row& row:counter) {
            for(auto [x,y]:row) std::cerr<<x<<','<<y<<' ';
            std::cerr<<'\n';
        }
        throw std::runtime_error("blocking pair of colors exists");
    }
}

Row shift(int m,int d) {
    Row r;
    for(int x=0;x<m;++x) r.push_back({x,(x+d)%m});
    return r;
}

// Any two size-m matchings up to relabeling. Fix the first to the identity.
// Index the second so that its k shared left vertices are 0,...,k-1,
// using simultaneous relabeling of the first matching's paired endpoints.
// The other left vertices are fresh. Enumerate every partial injection of
// these m indices into the first row's right vertices; label remaining
// right vertices freshly in encounter order.
void pairs(int m) {
    Stats s;
    Family f{shift(m,0),Row(m)};
    for(int k=0;k<=m;++k) {
        auto rec = [&](auto&& self,int i,Mask used,int fresh)->void {
            if(i==m) {two_free(f,m,s); return;}
            int x=i<k?i:m+i-k;
            for(int y=0;y<m;++y) if(!(used&bit(y))) {
                f[1][i]={x,y}; self(self,i+1,used|bit(y),fresh);
            }
            f[1][i]={x,fresh}; self(self,i+1,used,fresh+1);
        };
        rec(rec,0,0,m);
    }
    std::cout<<"arbitrary-pairs n=4 prefixes="<<s.count<<" one-edge-pruned="<<s.resolved<<" joint-pruned="<<(s.count-s.resolved)<<std::endl;
}

// For n-2 cyclic rows of order n+1, color reordering and translating all
// right labels allow a nondecreasing multiset of shifts beginning with 0.
void cyclic(int n) {
    int m=n+1;
    Family f{shift(m,0)};
    Stats s;
    auto rec = [&](auto&& self,int d)->void {
        if((int)f.size()==n-2) {two_free(f,m,s);return;}
        for(int j=d;j<m;++j) {
            f.push_back(shift(m,j));self(self,j);f.pop_back();
        }
    };
    rec(rec,0);
    std::cout<<"cyclic n="<<n<<" prefixes="<<s.count<<" one-edge-pruned="<<s.resolved<<" joint-pruned="<<(s.count-s.resolved)<<std::endl;
}

// First color is the identity. Simultaneous permutation of both endpoint
// sets preserves it, so the second need only range over cycle types.
// The third is any permutation; the other two colors have arbitrary support.
void dense_five() {
    int m=6;
    Family f{shift(m,0),{},{}};
    Stats s;
    auto partitions=[&](auto&& self,int start,int least)->void {
        if(start==m) {
            Row p=shift(m,0);
            do {
                f[2]=p;
                two_free(f,m,s);
            } while (std::next_permutation(p.begin(),p.end(),
                [](auto a,auto b){return a.second<b.second;}));
            return;
        }
        for(int len=least;start+len<=m;++len) {
            for(int i=0;i<len;++i)
                f[1].push_back({start+i,start+(i+1)%len});
            self(self,start+len,len);
            f[1].resize(start);
        }
    };
    partitions(partitions,0,1);
    std::cout<<"dense n=5 prefixes="<<s.count<<" one-edge-pruned="<<s.resolved
        <<" joint-pruned="<<(s.count-s.resolved)<<std::endl;
}

Family barat_wanless(int n) {
    Family f;
    int h=n/2,core=n-h+1;
    for(int c=0;c<n;++c) {
        Row r=shift(n,0);
        if(c>=h) for(int j=0;j<core;++j) r[j].second=(j+1)%core;
        if(c<h-1) {
            int t=core+c,z=n+c;
            r[t]={t,z};r.push_back({z,t});
        }
        f.push_back(r);
    }
    return f;
}

// Replace (x,y) by (x,v),(u,y). Also allow appending (u,v) to the row.
// Every remaining row in the experiment shares u,v. Distinct fresh labels
// per row then follow by identifying them on each side, provided they are
// disjoint from the starting support. Such identification preserves each row.
void split_search(int n,bool bw) {
    Family f;
    if(bw) {f=barat_wanless(n);check(f,false);}
    else for(int c=0;c<n;++c) f.push_back(shift(n,c));
    int limit=board(f).L;
    long long count=0,simple=0;
    auto rec=[&](auto&& self,int c,int u,int v,bool anchored)->void {
        if(c==n) {
            ++count;
            check(f,true);
            simple+=is_simple(f);
            return;
        }
        Row& row=f[c];
        if((int)row.size()>n) {self(self,c+1,u,v,anchored);return;}
        row.push_back({u,v});
        self(self,c+1,u,v,anchored);
        row.pop_back();
        // On a cyclic base, translation on both sides fixes every shift
        // and the appended edges; anchor the first split's left label at 0.
        for(int i=0;i<((anchored || bw)?n:1);++i) {
            auto [x,y]=row[i];
            row[i]={x,v};
            row.push_back({u,y});
            self(self,c+1,u,v,true);
            row.pop_back(); row[i]={x,y};
        }
    };
    // For BW, use any of its auxiliary labels, or one fresh label, on each
    // side; the size-n rows all have original labels 0,...,n-1 only.
    for(int u=n;u<=limit;++u) for(int v=n;v<=limit;++v)
        rec(rec,0,u,v,false);
    std::cout<<(bw?"BW":"Latin")<<"-split n="<<n<<" tested="<<count
        <<" simple="<<simple<<" nonsimple="<<(count-simple)<<std::endl;
}

void controls() {
    // Full extension checker must reconstruct an actual obstruction one
    // below the requested edge threshold, even when both colors are free.
    for(int n=4;n<=8;++n) {
        Family original=barat_wanless(n);
        original.resize(n-2);
        auto b=board(original);
        std::vector<Mask> viable(b.L+1);
        for(int x=0;x<=b.L;++x) for(int y=0;y<=b.R;++y)
            if(blocks_edge(original,x,y,b,n)) viable[x]|=bit(y);
        Family counter;
        if(!finish_two(original,b,n,viable,counter))
            throw std::logic_error("failed to reconstruct size-n obstruction");
    }
    std::cout<<"reconstructed five rainbow-free extensions (n=4..8)"<<std::endl;
}

void perturb(int n) {
    std::mt19937_64 rng(20261129+n);
    auto rd=[&](int k){return (int)(rng()%k);};
    int m=n+1, trials=30000;
    long long simple=0;
    Family base=barat_wanless(n);
    check(base,false);
    if(n%2==0) {
        Family latin;
        for(int j=0;j<n;++j) latin.push_back(shift(n,j));
        check(latin,false);
    }
    for(int t=0;t<trials;++t) {
        Family f;
        if(t%3==0) {
            f=base;
            for(auto& r:f) if((int)r.size()==n) {
                int i=rd(n);
                auto [x,y]=r[i];
                int u=n+n/2+rd(3),v=n+n/2+rd(3);
                r[i]={x,v}; r.push_back({u,y});
            }
        } else if(t%3==1) {
            // Start with n rows of the cyclic square of order n and split
            // one edge of each row. Reuse of new endpoints is permitted.
            for(int c=0;c<n;++c) {
                Row r=shift(n,c);
                int i=rd(n); auto [x,y]=r[i];
                r[i]={x,n+rd(n)};r.push_back({n+rd(n),y}); f.push_back(r);
            }
        } else {
            // Arbitrary injections into independently sampled supports.
            int L=m+rd(m),R=m+rd(m);
            std::vector<int> left(L),right(R);
            std::iota(left.begin(),left.end(),0);std::iota(right.begin(),right.end(),0);
            for(int c=0;c<n;++c) {
                for(int j=0;j<m;++j) {
                    std::swap(left[j],left[j+rd(L-j)]);
                    std::swap(right[j],right[j+rd(R-j)]);
                }
                Row r;
                for(int j=0;j<m;++j) r.push_back({left[j],right[j]});
                f.push_back(r);
            }
        }
        // Vary permutations within rows or split individual endpoint labels.
        for(int k=rd(7);k>0;--k) {
            Row& r=f[rd(n)]; int i=rd(m),j=rd(m);
            if(rd(4)==0) {
                auto &e=r[i];
                int label=2*n+8+k;
                if(rd(2)) e.first=label; else e.second=label;
            } else std::swap(r[i].second,r[j].second);
        }
        check(f,true);
        simple+=is_simple(f);
    }
    // Force simple samples by preserving simplicity at each switch.
    for(int t=0;t<trials;++t) {
        Family f;
        for(int c=0;c<n;++c) f.push_back(shift(m,c));
        for(int k=1+rd(3*m);k>0;--k) {
            Row& r=f[rd(n)];
            int i=rd(m),j=rd(m);
            if(rd(3)==0) {
                int label=2*n+8+k;
                if(rd(2)) r[i].first=label; else r[i].second=label;
            } else {
                std::swap(r[i].second,r[j].second);
                if(!is_simple(f)) std::swap(r[i].second,r[j].second);
            }
        }
        if(!is_simple(f)) throw std::logic_error("simple switch invariant");
        check(f,true);
    }
    std::cout<<"perturb n="<<n<<" tested="<<(trials*2)<<" simple="<<(simple+trials)
        <<" nonsimple="<<(trials-simple)<<std::endl;
}

int main(int argc,char** argv) {
    if(argc<2) return 1;
    std::string mode=argv[1];
    if(mode=="controls") {controls();return 0;}
    if(mode=="dense") {dense_five();return 0;}
    if(mode=="pairs") {pairs(5);return 0;}
    for(int n=argc>2?std::stoi(argv[2]):4; n<=(argc>2?std::stoi(argv[2]):8); ++n) {
        if(n<4||n>8) return 1;
        if(mode=="cyclic") cyclic(n);
        else if(mode=="latin") split_search(n,false);
        else if(mode=="bw") split_search(n,true);
        else if(mode=="perturb") perturb(n);
        else return 1;
    }
}
