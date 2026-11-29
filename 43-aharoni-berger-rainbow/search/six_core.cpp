// Test six colors of size seven with four perfect matchings on the same
// seven-by-seven board. The remaining two matchings have arbitrary support.
// Build with c++ -std=c++17 -O3 search/six_core.cpp -o tmp/six_core.
// Run without arguments for all cases, or supply a start index and shard size.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Perm = array<int,7>;
using Mask = uint32_t;
using Row = array<Mask,15>;
using Family = array<Perm,3>;

bool matching(const Row &adj,int target) {
    array<int,15> owner; owner.fill(-1);
    auto augment = [&](auto &&self,int u,Mask &seen) -> bool {
        for(Mask options=adj[u]&~seen; options; options&=options-1) {
            int v=__builtin_ctz(options);
            if(seen & (1u<<v)) continue;
            seen|=1u<<v;
            if(owner[v]<0 || self(self,owner[v],seen)){owner[v]=u;return true;}
        }
        return false;
    };
    int count=0;
    for(int i=0;i<15;i++){
        Mask seen=0;
        if(augment(augment,i,seen) && ++count==target) return true;
    }
    return false;
}

struct Test {
    // Table of whether some first-three rainbow avoids these two masks.
    bool good[128][128]{};
    Test(const Family &f) {
        for(int i=0;i<7;i++) for(int j=0;j<7;j++) for(int k=0;k<7;k++){
            int l=(1<<i)|(1<<j)|(1<<k);
            int r=(1<<f[0][i])|(1<<f[1][j])|(1<<f[2][k]);
            if(__builtin_popcount(l)==3 && __builtin_popcount(r)==3) good[127^l][127^r]=true;
        }
        // Downward closure under omitting a forbidden endpoint.
        for(int l=127;l>=0;l--) for(int r=127;r>=0;r--) if(good[l][r]){
            for(int i=l;i;i&=i-1)good[l^(i&-i)][r]=true;
            for(int i=r;i;i&=i-1)good[l][r^(i&-i)]=true;
        }
    }
    static int bit(int i){return i<7?1<<i:0;}
    // A pair of far-end edges forbids at most two labels on each shore.
    // Enumerate exactly which fourth permutations avoid every usable edge.
    // Lexicographic permutation ranks allow a compact list per permutation.
    void bad_lists(vector<vector<pair<int,int>>> &bad) const {
        for(int l=0;l<128;l++) if(__builtin_popcount(l)<=2)
        for(int r=0;r<128;r++) if(__builtin_popcount(r)<=2) {
            int choices[7]{};
            for(int x=0;x<7;x++) for(int y=0;y<7;y++) {
                if((l&bit(x)) || (r&bit(y)) || !good[l|bit(x)][r|bit(y)])
                    choices[x]|=bit(y);
            }
            static constexpr int fact[]={1,1,2,6,24,120,720};
            auto walk=[&](auto&&self,int x,int avail,int rank)->void {
                if(x==7){bad[rank].emplace_back(l,r);return;}
                for(int ys=avail & choices[x];ys;ys&=ys-1) {
                    int col=ys&-ys;
                    int next=rank+__builtin_popcount(avail&(col-1))*fact[6-x];
                    self(self,x+1,avail^col,next);
                }
            };
            walk(walk,0,127,0);
        }
    }
    // Seven old + eight outside labels suffice for testing one anchor and
    // seven neighbors at any point in the symmetric peeling.
    static bool excluded(const vector<pair<int,int>> &bad) {
        if(bad.empty())return true;
        bool matrix[128][128]{};
        bool interior=true;
        for(auto [l,r]:bad){
            matrix[l][r]=true;
            if(__builtin_popcount(l)<2 || __builtin_popcount(r)<2)interior=false;
        }
        // If every forbidden footprint uses two old labels on each side,
        // an outside edge has no bad disjoint neighbor. Every size-seven
        // matching has at least five edges disjoint from a fixed edge.
        // The two colors therefore require at least 35 ordered bad pairs;
        // each 2-by-2 footprint contributes at most four.
        if(interior && bad.size()*4<35)return true;
        // Every edge of one of the two unknown colors needs seven possible
        // neighbors in the other color, including those that meet it
        // and hence immediately prevent a rainbow. The seven neighbor edges
        // must be disjoint from one another.
        int top=interior?7:15;
        Row live{};
        for(int i=0;i<top;i++) live[i]=(1u<<top)-1;
        bool changed;
        do {
            changed=false;
            Row next=live;
            for(int i=0;i<top;i++) for(int j=0;j<top;j++) {
                if(!(live[i]&(1u<<j))) continue;
                Row neighbors{};
                for(int x=0;x<top;x++) {
                    if(x==i){neighbors[x]=live[x];continue;}
                    for(Mask ys=live[x];ys;ys&=ys-1) {
                        int y=__builtin_ctz(ys);
                        if(y==j || matrix[bit(i)|bit(x)][bit(j)|bit(y)])neighbors[x]|=1u<<y;
                    }
                }
                if(!matching(neighbors,7)){
                    next[i]&=~(1u<<j);
                    changed=true;
                }
            }
            live=next;
        }while(changed);
        return !matching(live,7);
    }

};

int main(int argc,char**argv) {
    const int first=argc>1?atoi(argv[1]):0, limit=argc>2?atoi(argv[2]):100000;
    Perm id={0,1,2,3,4,5,6}, pi=id;
    vector<Perm> all;
    map<vector<int>,Perm> reps;
    do {
        all.push_back(pi);
        bool seen[7]{};
        vector<int> lengths;
        for(int i=0;i<7;i++) if(!seen[i]){
            int j=i,k=0;
            do {seen[j]=true;j=pi[j];k++;} while(!seen[j]);
            lengths.push_back(k);
        }
        sort(lengths.begin(),lengths.end()); reps.emplace(lengths,pi);
    } while(next_permutation(pi.begin(),pi.end()));
    int idnum=0,covered=0,unresolved=0, triples=0;
    // Normalize the first color to the identity. Conjugation preserves it.
    // Then fix the cycle type of the second color and quotient the third by
    // the permutations commuting with that representative.
    for(const auto &[cycle,p]:reps){
        vector<Perm> centralizer;
        for(auto &s:all){
            bool ok=true;
            for(int i=0;i<7;i++) if(s[p[i]]!=p[s[i]])ok=false;
            if(ok)centralizer.push_back(s);
        }
        set<Perm> seen;
        for(const auto &q:all){
            if(seen.count(q))continue;
            for(auto &s:centralizer){
                Perm r{};
                for(int i=0;i<7;i++)r[s[i]]=s[q[i]];
                seen.insert(r);
            }
            int index=idnum++;
            if(index<first || index>=first+limit)continue;
            Test test({id,p,q});
            triples++;
            vector<vector<pair<int,int>>> bad(5040);
            test.bad_lists(bad);
            for(const auto &w:bad)
                if(Test::excluded(w))covered++;else unresolved++;
        }
    }
    cout<<"normalized triples "<<idnum<<" examined "<<triples<<" four-permutation prefixes "<<covered+unresolved
        <<" excluded "<<covered<<" unresolved "<<unresolved<<'\n';
    return unresolved!=0;
}
