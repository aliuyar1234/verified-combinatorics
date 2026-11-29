// Literal count of all unordered multisets of five part labels; all parts
// have equal mass. No transitivity, interpolation or sign expansion is used.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <algorithm>
using U128 = __uint128_t;
using Bits = std::array<uint64_t,8>;
constexpr int N=512,D=188;
constexpr uint64_t H[4]={0xe88181178117177eULL,0x173e5ee876e8e880ULL,
                         0x167c7ae06ec8a801ULL,0x173e5ee876e8e880ULL};
constexpr uint64_t F[4]={0,0x0040200008000001ULL,0x0102040810204080ULL,0x0040200008000001ULL};
int parity(unsigned x){return std::popcount(x)&1;}
int red(int i,int j){
    int x=i%256,y=j%256,z=x^y;
    if((H[z/64]>>(z%64))&1) return D;
    if(!((F[z/64]>>(z%64))&1)) return 0;
    if(parity(x&73)) std::swap(x,y);
    bool sign=(parity(x&142)*parity(y&135))^(parity(x&9)*parity(y&9));
    return ((i/256==j/256)!=sign) ? 188 : 58;
}
struct Counter {
    // Nonzero weights are either D or a single fractional numerator.
    Bits support[N]{},frac[N]{};
    uint64_t histogram[11]{};
    int path[5]{};
    template<int k>
    void count(Bits candidates,int start,int power,int multiplicity,int run){
        for(int w=start/64;w<8;w++){
            uint64_t bits=candidates[w];
            if(w==start/64) bits&=(~uint64_t(0)<<(start%64));
            while(bits){
                int x=64*w+std::countr_zero(bits);bits&=bits-1;
                int e=power;
                for(int j=0;j<k;j++) e+=(frac[path[j]][w]>>(x%64))&1;
                int copies=(k>0 && x==start)?run+1:1;
                // Incremental multinomial coefficient for the sorted prefix.
                int mult=multiplicity*(k+1)/copies;
                if constexpr(k==4) histogram[e]+=mult;
                else{
                    path[k]=x;
                    Bits next{};
                    for(int u=w;u<8;u++) next[u]=candidates[u]&support[x][u];
                    count<k+1>(next,x,e,mult,copies);
                }
            }
        }
    }
    U128 run(bool blue){
        for(int i=0;i<N;i++)for(int j=0;j<N;j++){
            int p=blue?D-red(i,j):red(i,j);
            if(p) support[i][j/64]|=uint64_t(1)<<(j%64);
            if(p && p!=D) frac[i][j/64]|=uint64_t(1)<<(j%64);
        }
        Bits all;all.fill(~uint64_t(0));count<0>(all,0,0,1,0);
        U128 sum=0;
        for(int k=0;k<=10;k++){
            U128 value=histogram[k];
            for(int j=0;j<10;j++)value*=j<k?(blue?130:58):D;
            sum+=value;
        }
        return sum;
    }
};
std::string decimal(U128 n){
    std::string out;
    do{out.push_back('0'+n%10);n/=10;}while(n);
    std::reverse(out.begin(),out.end());return out;
}
int main(){
    U128 redTotal=Counter{}.run(false),blueTotal=Counter{}.run(true);
    std::cout<<decimal(redTotal)<<'\n'<<decimal(blueTotal)<<'\n';
    return decimal(redTotal+blueTotal)=="3199564424160252879585802534780928" ? 0 : 1;
}
