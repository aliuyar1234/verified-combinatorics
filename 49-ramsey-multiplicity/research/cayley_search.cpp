// Exact orbit-flip search on balanced, blue-diagonal Cayley blow-ups.
// Coordinates encode Z_m x F_2^k, optionally with a dihedral first factor.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <random>
#include <stdexcept>
#include <thread>
#include <vector>

using Mask=std::array<uint64_t,32>;
using Counts=std::array<int64_t,6>;
struct Family {int odd,binary; bool dihedral=false; int ternary=1; bool splitTernary=false;};
struct Graph {
    int n,words,t;
    Family f;
    std::vector<int> inv;
    std::vector<uint16_t> product;
    std::vector<Mask> red;
    std::vector<bool> generator;
    Graph(Family fam,int t,std::mt19937& rng):n(fam.odd*fam.binary*fam.ternary),words((n+63)/64),
        t(t),f(fam),inv(n),product(n*n),red(n),generator(n) {
        if(n>2048 || !std::has_single_bit(unsigned(f.binary))) throw std::runtime_error("group size");
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
            int x=i/f.binary,y=j/f.binary;
            int u=x%f.odd,v=y%f.odd;
            int a=(u+v)%f.odd;
            if(f.dihedral){
                int m=f.odd/2;
                a=(((u/m)^(v/m))*m+(u%m+(u/m?-1:1)*(v%m)+m)%m);
            }
            int c=(x/f.odd+y/f.odd)%f.ternary;
            if(f.splitTernary) {
                int l=x/f.odd,r=y/f.odd;
                c=((l/3+r/3)%3)*3+(l%3+r%3)%3;
            }
            int z=(c*f.odd+a)*f.binary+((i^j)%f.binary);
            product[i*n+j]=z;
            if(z==0) inv[i]=j;
        }
        for(int g=1;g<n;g++) if(g<=inv[g] && (rng()&1)) flip(g);
    }
    void seed(std::mt19937& rng) {
        constexpr uint64_t hard[4]={0xe88181178117177eULL,0x173e5ee876e8e880ULL,
                                   0x167c7ae06ec8a801ULL,0x173e5ee876e8e880ULL};
        constexpr uint64_t frac[4]={0,0x0040200008000001ULL,0x0102040810204080ULL,0x0040200008000001ULL};
        for(int g=1;g<n;g++) if(g<=inv[g]) {
            bool on=generator[g];
            if(t==4 && f.binary>=64 && !f.dihedral && f.odd%3==0){
                int a=g/f.binary%f.odd%3, z=g%64, x=z%16;
                bool inside=(x==0 || std::has_single_bit(unsigned(x)) || x==15);
                if(z&16) on=a==0 ? inside && rng()%41<32 : !inside;
                else if(a==0) on=(z&32)?(x==0?rng()%41<22:inside):!inside;
                else on=(z&32)?!inside:inside;
            }else if(t==5 && f.binary>=256){
                int x=g%256;
                on=((hard[x/64]>>(x%64))&1) ||
                   (((frac[x/64]>>(x%64))&1) && rng()%188<123);
            }
            if(on!=generator[g]) flip(g);
        }
    }
    void flip(int g) {
        generator[g]=generator[inv[g]]=!generator[g];
        for(int x=0;x<n;x++) {
            int y=product[x*n+g],z=product[x*n+inv[g]];
            red[x][y/64]^=uint64_t(1)<<(y%64);
            if(y!=z) red[x][z/64]^=uint64_t(1)<<(z%64);
        }
    }
    uint64_t neighbors(bool r,int a,int w) const {
        if(r) return red[a][w];
        uint64_t bits=~red[a][w];
        if(a/64==w) bits &= ~(uint64_t(1)<<(a%64));
        if(w+1==words && n%64) bits &= (uint64_t(1)<<(n%64))-1;
        return bits;
    }
    template<class F> void each(Mask mask,F visit) const {
        for(int w=0;w<words;w++) while(mask[w]) {
            int i=w*64+std::countr_zero(mask[w]); mask[w]&=mask[w]-1;
            visit(i,mask);
        }
    }
    Counts all(bool r) const {
        Counts h{}; h[1]=1; Mask first{};
        for(int w=0;w<words;w++) first[w]=neighbors(r,0,w);
        each(first,[&](int a,const Mask& tail) {
            ++h[2]; Mask second{};
            for(int w=a/64;w<words;w++) second[w]=tail[w]&neighbors(r,a,w);
            each(second,[&](int b,const Mask& after){
                ++h[3]; Mask third{};
                for(int w=b/64;w<words;w++) {
                    third[w]=after[w]&neighbors(r,b,w); h[4]+=std::popcount(third[w]);
                }
                if(t==5) each(third,[&](int c,const Mask& rest){
                    for(int w=c/64;w<words;w++) h[5]+=std::popcount(rest[w]&neighbors(r,c,w));
                });
            });
        });
        for(int j=1;j<=t;j++) h[j]=h[j]*n/j;
        return h;
    }
    bool changed(int u,int v,int g) const {
        return product[u*n+g]==v || product[u*n+inv[g]]==v;
    }
    // A clique hit h times contributes 1/h to each incident changed edge.
    // The common denominator 2520 covers h=1,...,10.
    Counts affected(bool r,int g) const {
        Counts h{}; h[2]=2520; Mask common{};
        for(int w=0;w<words;w++) common[w]=neighbors(r,0,w)&neighbors(r,g,w);
        each(common,[&](int a,const Mask& tail){
            int ha=1+changed(a,0,g)+changed(a,g,g);
            h[3]+=2520/ha;
            Mask pair{};
            for(int w=a/64;w<words;w++) pair[w]=tail[w]&neighbors(r,a,w);
            each(pair,[&](int b,const Mask& after){
                int hb=ha+changed(b,0,g)+changed(b,g,g)+changed(b,a,g);
                h[4]+=2520/hb;
                if(t!=5) return;
                int hits=0;
                for(int w=b/64;w<words;w++) hits+=std::popcount(after[w]&neighbors(r,b,w));
                h[5]+=hits*(2520/hb);
                // Only neighbors of the four fixed vertices in the flipped
                // orbit can have a different denominator.
                std::array<int,8> seen{}; int used=0;
                for(int v:{0,g,a,b}) for(int step:{g,inv[g]}) {
                    int z=product[v*n+step];
                    if(std::find(seen.begin(),seen.begin()+used,z)!=seen.begin()+used) continue;
                    seen[used++]=z;
                    if(!((after[z/64]&neighbors(r,b,z/64))>>(z%64)&1)) continue;
                    int hz=hb+changed(z,0,g)+changed(z,g,g)+changed(z,a,g)+changed(z,b,g);
                    h[5]+=2520/hz-2520/hb;
                }
            });
        });
        int orbit=inv[g]==g?n/2:n;
        for(int j=2;j<=t;j++) {
            if((h[j]*orbit)%2520) throw std::runtime_error("orbit divisibility");
            h[j]=h[j]*orbit/2520;
        }
        return h;
    }
    int64_t contribution(bool r,const Counts& h) const {
        constexpr int onto[2][6]={{0,1,14,36,24,0},{0,1,30,150,240,120}};
        int64_t value=0;
        for(int k=r?t:1;k<=t;k++) value+=h[k]*onto[t-4][k];
        return value;
    }
    int64_t score() const {return contribution(true,all(true))+contribution(false,all(false));}
};

std::mutex output;
void search(Family family,int t,int sweeps,int job,std::string dest,bool seeded) {
    std::mt19937 rng(170141u+job);
    Graph g(family,t,rng);
    if(seeded) g.seed(rng);
    std::vector<int> choices,until(g.n);
    for(int x=1;x<g.n;x++) if(x<=g.inv[x]) choices.push_back(x);
    int64_t current=g.score(),initial=current,best=current;
    std::vector<bool> winner=g.generator;
    for(int i=0;i<sweeps;i++){
        int x=choices[rng()%choices.size()];
        if(until[x]>i) continue;
        bool old=g.generator[x];
        auto loss=g.contribution(old,g.affected(old,x)); g.flip(x);
        auto gain=g.contribution(!old,g.affected(!old,x));
        auto diff=gain-loss;
        double temp=double(initial)/g.n*.04*(1.-double(i)/sweeps);
        if(diff<=0 || std::generate_canonical<double,32>(rng)<std::exp(-double(diff)/temp)){
            current+=diff; until[x]=i+5;
            if(current<best){best=current;winner=g.generator;}
        }else g.flip(x);
    }
    if(current!=g.score()) throw std::runtime_error("delta disagrees with direct count");
    for(int x:choices) if(g.generator[x]!=winner[x]) g.flip(x);
    if(best!=g.score()) throw std::runtime_error("winner recount failed");
    std::lock_guard guard(output);
    std::ofstream file(dest+"/job-"+std::to_string(job)+".txt");
    if(!file) throw std::runtime_error("witness output");
    file<<family.odd<<' '<<family.binary<<' '<<family.dihedral<<' '<<family.ternary<<' '<<t<<'\n';
    for(int x:choices) if(winner[x]) file<<x<<' ';
    file<<'\n'<<best<<'\n';
    std::cout<<job<<' '<<g.n<<' '<<t<<' '<<initial<<' '<<best<<std::endl;
}
void controls(){
    for(Family f:std::vector<Family>{{5,1},{3,2},{8,1,true},{1,8}}) for(int t:{4,5}){
        std::mt19937 rng(81);
        Graph graph(f,t,rng);
        auto literal=[&](){
            int64_t total=0,limit=1;
            for(int j=0;j<t;j++) limit*=graph.n;
            for(int64_t code=0;code<limit;code++){
                auto v=code; int x[5];
                for(int j=0;j<t;j++){x[j]=v%graph.n;v/=graph.n;}
                bool allRed=true,allBlue=true;
                for(int i=0;i<t;i++) for(int j=0;j<i;j++) {
                    bool red=(graph.red[x[i]][x[j]/64]>>(x[j]%64))&1;
                    allRed &= red;allBlue &= !red;
                }
                total+=allRed||allBlue;
            }
            return total;
        };
        auto score=graph.score();
        if(literal()!=score) throw std::runtime_error("initial literal count mismatch");
        for(int g=1;g<graph.n;g++){
            bool old=graph.generator[g];
            score-=graph.contribution(old,graph.affected(old,g));
            graph.flip(g);
            score+=graph.contribution(!old,graph.affected(!old,g));
            if(literal()!=score || graph.score()!=score) throw std::runtime_error("literal delta mismatch");
        }
    }
}
int main(int argc,char** argv){
    if(argc==2 && std::string(argv[1])=="--test"){controls();return 0;}
    if(argc<4 || argc>5) return 1;
    std::vector<Family> fam={{1,256},{3,32,false,3},{3,128},{27,16},{1,512},{3,64,false,3},
      {3,256},{27,32},{1,1024},{3,128,false,3},{3,512},{1,2048},
      {5,64},{4,128},{288,1},{192,4,true},{4,128,true},{9,16,false,3},{3,16,false,9,true},{3,32,false,9,true}};
    int steps=std::stoi(argv[1]),threads=std::stoi(argv[2]);
    if(steps<1||threads<1||threads>32) return 2;
    std::atomic<int> next=0; std::vector<std::thread> pool;
    for(int i=0;i<threads;i++) pool.emplace_back([&](){
        for(;;){int j=next++; if(j>=int(2*fam.size())) break;
            search(fam[j/2],4+j%2,steps,j,argv[3],argc==5);}
    });
    for(auto& worker:pool) worker.join();
}
