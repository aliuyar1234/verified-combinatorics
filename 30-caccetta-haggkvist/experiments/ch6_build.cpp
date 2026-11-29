// Build integer flag products on triangle-free six-point oriented graphs.
// Output is whitespace-delimited: H graph; G roots type flag1 flag2 count;
// L kind canonical-five parent-mask allowed-count outside-count.
#include "ch6_graph.hpp"

std::vector<std::array<int,32>> marked(59049);
void initialize_masks() {
    // For each labeled five-graph and marked subset, transport the subset
    // into the canonical labeling and minimize over its automorphisms.
    for(auto& a:marked) a.fill(32);
    for(int h:representatives[5]) {
        Graph g=decode(h,5);
        for(auto& p:permutations[5]) {
            auto& masks=marked[code(g,p,5)];
            for(int m=1;m<32;++m) {
                int v=0;
                for(int i=0;i<5;++i) if(m & (1<<i)) v|=1<<p[i];
                masks[m]=std::min(masks[m],v);
            }
        }
    }
}
void products(int h, const std::vector<int>& pairflag) {
    Graph g=decode(h,6);
    std::map<std::array<int,4>,int> gram;
    for(auto p:permutations[6]) {
        for(int r : {0,2,4}) {
            int t=code(g,p,r);
            if(r && canonical[r][t]!=t) continue;
            int k=(6-r)/2;
            auto right=p;
            std::copy_n(p.begin()+r+k,k,right.begin()+r);
            int a=code(g,p,r+k), b=code(g,right,r+k);
            if(r==0) { a=canonical[3][a]; b=canonical[3][b]; }
            if(r==2) { a=pairflag[a]; b=pairflag[b]; }
            gram[{r,t,std::min(a,b),std::max(a,b)}]++;
        }
    }
    std::printf("H %d\n",h);
    for(auto [key,count]:gram)
        std::printf("G %d %d %d %d %d\n",key[0],key[1],key[2],key[3],count);
    std::map<std::array<int,3>,std::array<int,2>> linear;
    for(int last=0;last<6;++last) {
        Order p=identity; std::swap(p[last],p[5]);
        int f=code(g,p,5), t=canonical[5][f];
        int out=0,in=0;
        for(int i=0;i<5;++i) {
            if(g[p[i]][last]==1) out |= 1<<i;
            if(g[last][p[i]]==1) in |= 1<<i;
            auto& v=linear[{0,t,marked[f][1<<i]}];
            v[0]+=g[p[i]][last]==1; ++v[1];
        }
        for(int m=1;m<32;++m) {
            if((m & out)==m) continue; // inside the common neighborhood
            bool witnessed=false;
            for(int j=0;j<5 && !witnessed;++j) {
                witnessed=true;
                for(int i=0;i<5;++i)
                    if((m&(1<<i)) && i!=j && g[p[i]][p[j]]!=1) witnessed=false;
            }
            if(witnessed) {
                auto& v=linear[{1,t,marked[f][m]}];
                v[0]+=(m&in)==0; ++v[1];
            }
        }
    }
    for(auto [key,v]:linear)
        std::printf("L %d %d %d %d %d\n",key[0],key[1],key[2],v[0],v[1]);
}
int main() {
    representatives[0]={0};
    for(int n=1;n<=6;++n) enumerate(n);
    if(representatives[6].size()!=6583) return 1;
    initialize_masks();
    std::vector<int> pairflag(729);
    for(int i=0;i<729;++i)
        pairflag[i]=std::min(i,code(decode(i,4),{0,1,3,2,4,5},4));
    for(int h:representatives[6]) products(h,pairflag);
    return std::ferror(stdout) ? 1 : 0;
}
