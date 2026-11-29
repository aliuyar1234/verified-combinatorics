// Search four reversals that can grow together while all other pairs translate.
// The finite witnesses are independently validated for growth in Python.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
struct Candidate { int a,b; array<int,4> covers; };
struct ExactCover {
    vector<Candidate> pairs;
    vector<vector<int>> choices;
    vector<bool> used;
    vector<int> answer;
    int fuel=2500;
    bool dfs(int need) {
        if (!need) return true;
        if (--fuel<0) return false;
        int best=-1, count=10000;
        for (int i=0;i<(int)choices.size();++i) if (!used[i]) {
            int k=0;
            for(int c:choices[i]) {
                auto &e=pairs[c];
                if(!used[e.covers[0]]&&!used[e.covers[1]]&&!used[e.covers[2]]&&!used[e.covers[3]]) ++k;
                if(k>=count) break;
            }
            if(!k)return false;
            if(k<count){count=k;best=i;}
        }
        for(int c:choices[best]){
            auto &e=pairs[c];
            if(any_of(e.covers.begin(),e.covers.end(),[&](int i){return used[i];}))continue;
            for(int i:e.covers)used[i]=true;
            answer.push_back(c);
            if(dfs(need-1))return true;
            answer.pop_back();
            for(int i:e.covers)used[i]=false;
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    int d=stoi(argv[1]),m=stoi(argv[2]),hook=stoi(argv[3]),trials=stoi(argv[4]);
    int size=2*m+hook, s=m+2;
    mt19937 rng(d*65537+m*19+hook);
    vector<int> anchors(2*m-hook);
    iota(anchors.begin(),anchors.end(),0);
    for(int t=0;t<trials;++t){
        shuffle(anchors.begin(),anchors.end(),rng);
        vector<int> p(anchors.begin(),anchors.begin()+8);
        sort(p.begin(),p.end());
        if(p[2]-p[1]<d||p[6]-p[5]<d||(p[2]-p[1])%2==(p[6]-p[5])%2)continue;
        if((p[3]-p[0])%2==(p[7]-p[4])%2)continue;
        vector<int> small(m,0), big(m+4*s,0), r(size,0);
        bool ok=true;
        const array<pair<int,int>,4> rev={{{0,3},{1,2},{4,7},{5,6}}};
        for(auto [i,j]:rev){
            int delta=p[j]-p[i];
            if(delta<d||delta>=d+m||small[delta-d]++){ok=false;break;}
            for(int h=0;h<=s;++h){
                int x=delta+(j-i-1)*s+2*h-d;
                if(x<0||x>=m+4*s||big[x]++){ok=false;break;}
            }
            if(!ok)break;
        }
        if(!ok)continue;
        ExactCover e;
        vector<int> id(size,-1), sid(m,-1), bid(big.size(),-1);
        int ids=0;
        for(int i=0;i<size;++i){
            r[i]=lower_bound(p.begin(),p.end(),i)-p.begin();
            if(!binary_search(p.begin(),p.end(),i)&&(!hook||i!=2*m-1))id[i]=ids++;
        }
        for(int i=0;i<m;++i)if(!small[i])sid[i]=ids++;
        for(int i=0;i<(int)big.size();++i)if(!big[i])bid[i]=ids++;
        e.choices.resize(ids);e.used.resize(ids);
        for(int a=0;a<size;++a)if(id[a]>=0){
            for(int b=a+d;b<min(size,a+d+m);++b)if(id[b]>=0){
                int k=b-a-d, K=k+s*(r[b]-r[a]);
                if(sid[k]<0||K>=(int)bid.size()||bid[K]<0)continue;
                Candidate c={a,b,{id[a],id[b],sid[k],bid[K]}};
                for(int v:c.covers)e.choices[v].push_back(e.pairs.size());
                e.pairs.push_back(c);
            }
        }
        if(e.dfs(m-4)){
            cout<<d<<" "<<m<<" "<<hook;
            for(auto [i,j]:rev)cout<<" "<<p[i]<<","<<p[j];
            for(int k:e.answer)cout<<" "<<e.pairs[k].a<<","<<e.pairs[k].b;
            cout<<"\n";return 0;
        }
    }
    return 1;
}
