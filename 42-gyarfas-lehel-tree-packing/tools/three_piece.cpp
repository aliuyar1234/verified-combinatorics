// Bounded witness discovery for two trees and a residual on at most 16 vertices.
// Matches adjacency rows incrementally. Exhausting the node budget is a miss.
#include <array>
#include <bit>
#include <cstdint>

namespace {
constexpr int cap = 16;
using Mask = std::uint16_t;
using Domains = std::array<std::array<std::array<Mask,cap>,cap>,cap>;
struct Piece {
    unsigned* rows;
    int* map;
    std::array<unsigned,cap> twins{};
    Piece(int n, unsigned* g, int* output) : rows(g), map(output) {
        for (int i=0;i<n;++i) for (int j=0;j<i;++j)
            if (rows[i]==rows[j]) twins[i] |= 1u<<j;
    }
    unsigned representatives(unsigned free) const {
        unsigned result=free;
        for (unsigned m=free;m;m&=m-1) {
            int i=std::countr_zero(m);
            if (twins[i]&free) result ^= 1u<<i;
        }
        return result;
    }
};

struct Search {
    int n;
    unsigned* host;
    Piece a,b,c;
    int budget;
    bool visit(const Domains& domains,unsigned hf,unsigned af,unsigned bf,unsigned cf) {
        if (!hf) return true;
        if (--budget < 0) return false;
        const auto aa=a.representatives(af), bb=b.representatives(bf), cc=c.representatives(cf);
        int pick=-1, minimum=n*n*n+1;
        for (unsigned hm=hf;hm;hm&=hm-1) {
            int h=std::countr_zero(hm), cnt=0;
            for (unsigned am=aa;am && cnt<minimum;am&=am-1)
                for (unsigned bm=bb;bm;bm&=bm-1)
                    cnt+=std::popcount(domains[h][std::countr_zero(am)][std::countr_zero(bm)] & cc);
            if (!cnt) return false;
            if (cnt<minimum) { pick=h; minimum=cnt; }
        }
        unsigned hh=hf^(1u<<pick);
        for (unsigned am=aa;am;am&=am-1) {
            int i=std::countr_zero(am);
            for (unsigned bm=bb;bm;bm&=bm-1) {
                int j=std::countr_zero(bm);
                for (unsigned cm=domains[pick][i][j]&cc;cm;cm&=cm-1) {
                    int k=std::countr_zero(cm);
                    unsigned ax=af^(1u<<i), bx=bf^(1u<<j);
                    Domains next;
                    for (unsigned hs=hh;hs;hs&=hs-1) {
                        int h=std::countr_zero(hs);
                        int want=(host[pick]>>h)&1u;
                        for (unsigned as=ax;as;as&=as-1) {
                            int u=std::countr_zero(as);
                            int after=want-int((a.rows[i]>>u)&1u);
                            for (unsigned bs=bx;bs;bs&=bs-1) {
                                int v=std::countr_zero(bs);
                                int remaining=after-int((b.rows[j]>>v)&1u);
                                unsigned allowed=remaining==0 ? ~c.rows[k] : remaining==1 ? c.rows[k] : 0u;
                                next[h][u][v]=domains[h][u][v]&allowed;
                            }
                        }
                    }
                    a.map[i]=b.map[j]=c.map[k]=pick;
                    if (visit(next,hh,ax,bx,cf^(1u<<k))) return true;
                    if (budget<=0) return false;
                }
            }
        }
        return false;
    }
};
}

extern "C" int three_piece(int n,unsigned* h,unsigned* a,unsigned* b,unsigned* c,
                           int* pa,int* pb,int* pc,int budget) {
    if (n<=0 || n>cap) return 0;
    Search s{n,h,Piece(n,a,pa),Piece(n,b,pb),Piece(n,c,pc),budget};
    Domains d{};
    for (int x=0;x<n;++x) for (int i=0;i<n;++i)
        for (int j=0;j<n;++j) for (int k=0;k<n;++k)
            if (std::popcount(h[x])==std::popcount(a[i])+std::popcount(b[j])+std::popcount(c[k]))
                d[x][i][j] |= 1u<<k;
    unsigned all=(1u<<n)-1;
    return s.visit(d,all,all,all,all);
}
