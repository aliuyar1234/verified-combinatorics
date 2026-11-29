// Exact K4 homomorphism sum on equal-size coarse blocks. Input: row-major
// unsigned 32-bit edge numerators (native endian), then coarse count, size, D.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>

using U32 = uint32_t;
using U64 = uint64_t;
using U128 = __uint128_t;
using Wide = boost::multiprecision::uint256_t;
using Quad = std::array<int,4>;

// Add products without narrowing the 132-bit summands.
struct Accumulator {
    U128 lo = 0, hi = 0;
    void add(U128 uv, U32 w) {
        U128 lowProduct = U128(U64(uv)) * w;
        lo += U64(lowProduct);
        hi += (uv >> 64) * w + (lowProduct >> 64);
    }
    Wide value() const { return (Wide(hi) << 64) + lo; }
};

struct Counter {
    int m,q;
    U32 d;
    std::vector<int> type;
    std::vector<U32> tile;
    std::vector<U64> dots;
    std::vector<int> index;
    std::array<Wide,7> dPower;
    Counter(const std::vector<U32>& matrix, int m, int q, U32 d, bool blue)
        : m(m),q(q),d(d),type(m*m),tile(m*m*q*q),index((m+1)*(m+1)*m,-1) {
        dPower[0]=1;
        for(int k=1;k<=6;k++) dPower[k]=dPower[k-1]*d;
        for(int a=0;a<m;a++) for(int b=0;b<m;b++) {
            bool allZero=true,allFull=true;
            for(int x=0;x<q;x++) for(int y=0;y<q;y++) {
                U32 r=matrix[(a*q+x)*(m*q)+b*q+y];
                if(r>d || r!=matrix[(b*q+y)*(m*q)+a*q+x]) throw std::runtime_error("invalid matrix");
                if(blue) r=d-r;
                tile[((a*m+b)*q+x)*q+y]=r;
                allZero &= r==0; allFull &= r==d;
            }
            type[a*m+b]=allZero?0:allFull?1:2;
        }
    }
    bool fractional(int a,int b) const { return type[a*m+b]==2; }
    const U32* weights(int a,int b,int x) const { return &tile[((a*m+b)*q+x)*q]; }
    // Each leaf label is summed independently after the two centers are fixed.
    // Constant edges have already contributed their factor D.
    int contractions(int a,int b,int leaf) {
        bool ax=fractional(a,leaf), by=fractional(b,leaf);
        int& start=index[((ax?a:m)*(m+1)+(by?b:m))*m+leaf];
        if(start>=0) return start;
        int nx=ax?q:1, ny=by?q:1;
        start=int(dots.size());
        for(int x=0;x<nx;x++) for(int y=0;y<ny;y++) {
            U64 s=0;
            auto u=weights(a,leaf,x),v=weights(b,leaf,y);
            for(int k=0;k<q;k++) s+=U64(ax?u[k]:1)*(by?v[k]:1);
            dots.push_back(s);
        }
        return start;
    }
    Wide complete(Quad g) const {
        auto [a,b,c,e]=g;
        Wide total=0;
        std::array<U64,64> right;
        for(int x=0;x<q;x++) for(int y=0;y<q;y++) {
            U32 xy=weights(a,b,x)[y];
            if(!xy) continue;
            for(int z=0;z<q;z++) right[z]=U64(weights(a,e,x)[z])*weights(b,e,y)[z];
            Accumulator acc;
            for(int k=0;k<q;k++) {
                U64 left=U64(weights(a,c,x)[k])*weights(b,c,y)[k];
                U128 inner=0;
                auto edge=weights(c,e,k);
                for(int z=0;z<q;z++) inner+=U128(right[z])*edge[z];
                // Fold the 78-bit inner sum into two limbs.
                acc.lo+=U64(U128(U64(inner))*left);
                acc.hi+=(U128(U64(inner))*left >> 64)+(inner >> 64)*left;
            }
            total+=acc.value()*xy;
        }
        return total;
    }
    Wide count(Quad g) {
        std::array<int,4> deg{};
        int nf=0;
        for(int i=0;i<4;i++) for(int j=0;j<i;j++) {
            int t=type[g[i]*m+g[j]];
            if(t==0) return 0;
            if(t==2) { ++nf; ++deg[i]; ++deg[j]; }
        }
        if(nf==0) return dPower[6]*U64(q*q*q*q);
        if(nf==6) return complete(g);
        // Choose two nonadjacent leaf positions. Prefer isolated centers.
        int u=-1,v=-1;
        for(int i=0;i<4;i++) for(int j=0;j<i;j++)
            if(!fractional(g[i],g[j]) && (u<0 || deg[i]+deg[j]>deg[u]+deg[v])) {u=i;v=j;}
        int a=0; while(a==u||a==v) ++a;
        int b=6-u-v-a;
        int nx=deg[a]?q:1, ny=deg[b]?q:1;
        a=g[a]; b=g[b]; u=g[u]; v=g[v];
        int us=contractions(a,b,u), vs=contractions(a,b,v);
        bool xu=fractional(a,u), yu=fractional(b,u), xv=fractional(a,v), yv=fractional(b,v);
        bool xy=fractional(a,b);
        Accumulator acc;
        for(int x=0;x<nx;x++) {
            auto ul=dots.data()+us+(xu?x:0)*(yu?q:1);
            auto vl=dots.data()+vs+(xv?x:0)*(yv?q:1);
            auto edge=weights(a,b,x);
            for(int y=0;y<ny;y++) acc.add(U128(ul[yu?y:0])*vl[yv?y:0],xy?edge[y]:1);
        }
        return acc.value()*dPower[6-nf]*(q/nx)*(q/ny);
    }
    boost::multiprecision::cpp_int run(const std::vector<U32>& mass, std::ostream* terms) {
        boost::multiprecision::cpp_int total=0;
        for(int a=0;a<m;a++) for(int b=0;b<=a;b++) for(int c=0;c<=b;c++) for(int e=0;e<=c;e++) {
            int mult=(a==e)?1:(a==c||b==e)?4:(a==b&&c==e)?6:(a==b||b==c||c==e)?12:24;
            Wide t=mult*count({a,b,c,e});
            if(t==0) continue;
            if(terms) {
                std::array<uint8_t,4> ids={uint8_t(a),uint8_t(b),uint8_t(c),uint8_t(e)};
                double coeff=t.convert_to<double>();
                terms->write(reinterpret_cast<char*>(ids.data()),4);
                terms->write(reinterpret_cast<char*>(&coeff),sizeof(coeff));
            }
            total+=boost::multiprecision::cpp_int(t)*mass[a]*mass[b]*mass[c]*mass[e];
        }
        return total;
    }
};

int main(int argc,char** argv) {
    if(argc<5 || argc>7) return 1;
    int m=std::stoi(argv[2]),q=std::stoi(argv[3]); U32 d=std::stoul(argv[4]);
    if(m<1||m>192||q<1||q>40||d<1||d>(1u<<24)) return 2;
    std::vector<U32> r(m*q*m*q);
    std::ifstream in(argv[1],std::ios::binary);
    if(!in.read(reinterpret_cast<char*>(r.data()),r.size()*sizeof(U32))||in.peek()!=EOF) return 3;
    std::vector<U32> mass(m,1);
    if(argc>=6 && std::string(argv[5])!="-") {
        std::ifstream weights(argv[5]);
        for(auto& w : mass) if(!(weights>>w)) return 4;
        if(std::all_of(mass.begin(),mass.end(),[](auto w){return w==0;})) return 4;
    }
    std::ofstream terms;
    if(argc==7) { terms.open(argv[6],std::ios::binary); if(!terms) return 5; }
    for(bool blue : {false,true}) {
        Counter counter(r,m,q,d,blue);
        std::cout<<counter.run(mass,argc==7?&terms:nullptr)<<std::endl;
    }
}
