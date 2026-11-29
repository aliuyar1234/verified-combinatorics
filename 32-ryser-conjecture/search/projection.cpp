// Enumerate patterns on r rows with two rainbow (all-distinct) columns.
// Compile with c++ -std=c++17 -O3. Usage: ./projection 5 or ./projection 6.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Mask = uint64_t;
using Column = vector<int>; // list of row membership masks, ordered numerically
using Seed = array<int,4>;

struct Search {
    int r, width, pairs, cap;
    vector<Column> columns;
    vector<int> pairMask;
    vector<vector<int>> renamed;
    set<Seed> seen;
    map<int,int> remainingByOverlap;
    vector<Seed> residual;
    unordered_map<uint32_t,int> orbit;
    int rainbowId;
    // replace[id][i][j] changes row i to block j or to a fresh block.
    vector<array<array<int,7>,6>> replace;
    int valid = 0, survivors = 0, projectedResidual = 0;
    bool listOnly = false;

    void partitions(int row, Column blocks) {
        if (row == r) {
            sort(blocks.begin(), blocks.end());
            columns.push_back(blocks);
            return;
        }
        for (int j=0; j<(int)blocks.size(); ++j) {
            blocks[j] ^= 1<<row;
            partitions(row+1, blocks);
            blocks[j] ^= 1<<row;
        }
        blocks.push_back(1<<row);
        partitions(row+1, blocks);
    }

    Search(int rank, int limit) : r(rank), width(r-2), pairs(r*(r-1)/2), cap(limit) {
        partitions(0,{});
        sort(columns.begin(),columns.end());
        for (const auto &blocks: columns) {
            int mask=0, bit=0;
            for (int a=0;a<r;a++) for (int b=0;b<a;b++,bit++)
                for (int g:blocks) if ((g>>a & g>>b & 1) != 0) mask |= 1<<bit;
            pairMask.push_back(mask);
        }
        vector<int> p;
        for(int i=0;i<r;i++) p.push_back(i);
        do {
            vector<int> id;
            for (const auto &blocks:columns) {
                Column transformed;
                for (int block:blocks) {
                    int mask=0;
                    for(int i=0;i<r;i++) if(block>>i&1) mask |= 1<<p[i];
                    transformed.push_back(mask);
                }
                sort(transformed.begin(),transformed.end());
                id.push_back(lower_bound(columns.begin(),columns.end(),transformed)-columns.begin());
            }
            renamed.push_back(id);
        } while(next_permutation(p.begin(),p.end()));
    }

    void threats(const Seed &s, int i, int offset, int hits, Mask used, vector<Mask> &out) {
        if (__builtin_popcount((unsigned)hits) >= width) {
            out.push_back(used);
            return;
        }
        if (i==width) return;
        auto &blocks=columns[s[i]];
        threats(s,i+1,offset+blocks.size(),hits,used,out);
        for(int j=0;j<(int)blocks.size();j++)
            threats(s,i+1,offset+blocks.size(),hits|blocks[j],used|(Mask(1)<<(offset+j)),out);
    }

    bool cover(const vector<Mask> &out, Mask chosen, int budget) {
        auto bad=find_if(out.begin(),out.end(),[&](Mask row){return !(row&chosen);});
        if(bad==out.end()) return true;
        if(!budget) return false;
        for(Mask row=*bad; row; row &= row-1)
            if(cover(out,chosen|(row & -row),budget-1)) return true;
        return false;
    }

    // Include the two rainbow parts, allow a fresh label in every part,
    // and enforce the independently proved one-difference exclusion.
    void fullThreats(const vector<Column> &parts, int i, int offset, Mask used,
                     array<int,6> overlaps, vector<Mask> &out) {
        if(i==r) {
            for(int row=0;row<r;row++)
                if(overlaps[row]==0 || (overlaps[row]>cap && overlaps[row]!=r)) return;
            out.push_back(used);
            return;
        }
        auto &blocks=parts[i];
        fullThreats(parts,i+1,offset+blocks.size(),used,overlaps,out);
        for(int j=0;j<(int)blocks.size();j++) {
            auto next=overlaps;
            for(int row=0;row<r;row++) next[row]+=(blocks[j]>>row)&1;
            fullThreats(parts,i+1,offset+blocks.size(),used|(Mask(1)<<(offset+j)),next,out);
        }
    }

    void classify(const Seed &s) {
        if(seen.count(s)) return;
        for(auto &p:renamed) {
            Seed t{};
            for(int i=0;i<width;i++) t[i]=p[s[i]];
            sort(t.begin(),t.begin()+width);
            seen.insert(t);
        }
        for(int bit=0;bit<pairs;bit++) {
            int n=0;
            for(int i=0;i<width;i++) n+=(pairMask[s[i]]>>bit)&1;
            if(n>cap) return;
        }
        valid++;
        if(listOnly) {
            cout<<"seed";
            for(int i=0;i<width;i++){
                cout<<" [";
                for(int b:columns[s[i]]) cout<<' '<<b;
                cout<<" ]";
            }
            cout<<'\n';
            return;
        }
        vector<Mask> out;
        threats(s,0,0,0,0,out);
        sort(out.begin(),out.end(),[](Mask a, Mask b){
            return __builtin_popcountll(a)<__builtin_popcountll(b);
        });
        if(cover(out,0,r-1)) return;
        projectedResidual++;
        vector<Column> parts;
        for(int i=0;i<width;i++) parts.push_back(columns[s[i]]);
        Column rainbow;
        for(int i=0;i<r;i++) rainbow.push_back(1<<i);
        parts.push_back(rainbow);
        parts.push_back(rainbow);
        out.clear();
        fullThreats(parts,0,0,0,{},out);
        sort(out.begin(),out.end(),[](Mask a, Mask b){
            return __builtin_popcountll(a)<__builtin_popcountll(b);
        });
        if(cover(out,0,r-1)) return;
        survivors++;
        residual.push_back(s);
        int maxOverlap = 0;
        for(int j=0;j<pairs;j++) {
            int k=0;
            for(int i=0;i<width;i++) k += pairMask[s[i]]>>j&1;
            maxOverlap=max(maxOverlap,k);
        }
        remainingByOverlap[maxOverlap]++;
        cout<<"residual";
        for(int i=0;i<width;i++){
            cout<<" [";
            for(int b:columns[s[i]]) cout<<' '<<b;
            cout<<" ]";
        }
        cout<<'\n';
    }

    void enumerate(Seed s, int i, int from, int hits) {
        if(i==width) {
            if(hits==(1<<pairs)-1) classify(s);
            return;
        }
        for(int j=from;j<(int)columns.size();j++) {
            s[i]=j;
            enumerate(s,i+1,j,hits|pairMask[j]);
        }
    }

    uint32_t key(const Seed &s) const {
        uint32_t n=0;
        for(int i=0;i<width;i++) n=(n<<8)|s[i];
        return n;
    }

    void prepareExchange() {
        Column rainbow;
        for(int i=0;i<r;i++) rainbow.push_back(1<<i);
        rainbowId=lower_bound(columns.begin(),columns.end(),rainbow)-columns.begin();
        replace.resize(columns.size());
        for(int id=0;id<(int)columns.size();id++) {
            auto blocks=columns[id];
            for(int i=0;i<r;i++) for(int j=0;j<=(int)blocks.size();j++) {
                Column changed;
                for(int t=0;t<(int)blocks.size();t++) {
                    int b=(blocks[t] & ~(1<<i)) | (j==t ? 1<<i : 0);
                    if(b) changed.push_back(b);
                }
                if(j==(int)blocks.size()) changed.push_back(1<<i);
                sort(changed.begin(),changed.end());
                replace[id][i][j]=lower_bound(columns.begin(),columns.end(),changed)-columns.begin();
            }
        }
        for(int id=0;id<(int)residual.size();id++) for(auto &p:renamed) {
            Seed s{};
            for(int i=0;i<width;i++) s[i]=p[residual[id][i]];
            sort(s.begin(),s.begin()+width);
            orbit[key(s)]=id;
        }
    }

    // If an exchange gives another rainbow seed, it must be a surviving orbit.
    bool exchangesOK(const array<int,6> &parts, const array<int,6> &choice,
                     const vector<bool> &alive) {
        for(int drop=0;drop<r;drop++) {
            Seed core{};
            int used=0;
            for(int i=0;i<r;i++) {
                int id=replace[parts[i]][drop][choice[i]];
                if(id!=rainbowId) {
                    if(used==width) {used++; break;}
                    core[used++]=id;
                }
            }
            if(used>width) continue;
            while(used<width) core[used++]=rainbowId;
            sort(core.begin(),core.begin()+width);
            auto it=orbit.find(key(core));
            if(it==orbit.end() || !alive[it->second]) return false;
        }
        return true;
    }

    void exchangeThreats(const array<int,6> &parts, array<int,6> choice,
                         int i, int offset, Mask used, array<int,6> overlaps,
                         const vector<bool> &alive, vector<Mask> &out) {
        if(i==r) {
            for(int j=0;j<r;j++) if(overlaps[j]==0 || (overlaps[j]>cap && overlaps[j]!=r)) return;
            if(exchangesOK(parts,choice,alive)) out.push_back(used);
            return;
        }
        const auto &blocks=columns[parts[i]];
        for(int j=0;j<=(int)blocks.size();j++) {
            choice[i]=j;
            auto next=overlaps;
            Mask nextUsed=used;
            if(j<(int)blocks.size()) {
                for(int a=0;a<r;a++) next[a]+=(blocks[j]>>a)&1;
                nextUsed |= Mask(1)<<(offset+j);
            }
            exchangeThreats(parts,choice,i+1,offset+blocks.size(),nextUsed,next,alive,out);
        }
    }

    void exchange() {
        prepareExchange();
        vector<bool> alive(residual.size(),true);
        for(int round=1;;round++) {
            auto next=alive;
            for(int id=0;id<(int)residual.size();id++) if(alive[id]) {
                array<int,6> parts{};
                copy_n(residual[id].begin(),width,parts.begin());
                parts[width]=parts[width+1]=rainbowId;
                vector<Mask> out;
                exchangeThreats(parts,{},0,0,0,{},alive,out);
                sort(out.begin(),out.end(),[](Mask a, Mask b){
                    return __builtin_popcountll(a)<__builtin_popcountll(b);
                });
                if(cover(out,0,r-1)) next[id]=false;
            }
            cout<<"exchange round "<<round<<" remaining "<<count(next.begin(),next.end(),true)<<endl;
            if(next==alive) break;
            alive.swap(next);
        }
        for(int id=0;id<(int)residual.size();id++) if(alive[id]) {
            cout<<"survivor";
            for(int i=0;i<width;i++){
                cout<<" [";
                for(int b:columns[residual[id][i]]) cout<<' '<<b;
                cout<<" ]";
            }
            cout<<'\n';
        }
    }

    void run() {
        enumerate({},0,0,0);
        cout<<"rank "<<r<<", overlap cap "<<cap<<", valid orbits "<<valid<<", projection residual "<<projectedResidual<<", full residual "<<survivors<<'\n';
        if(listOnly)return;
        exchange();
        for(auto [k,count]:remainingByOverlap) cout<<"maximum seed overlap "<<k<<": "<<count<<'\n';
    }
};

int main(int argc, char **argv) {
    int r=(argc>=2 && argc<=4) ? atoi(argv[1]) : 0;
    if(r!=5 && r!=6) return 1;
    int cap=argc>=3 ? atoi(argv[2]) : r-2;
    if(cap<1 || cap>r-2) return 1;
    Search search(r,cap);
    if(argc==4 && std::string(argv[3])!="list")return 1;
    search.listOnly=argc==4;
    search.run();
}
