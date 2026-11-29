// Bounded C++20 search for the two-budget elimination game, including order nine.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;
using Clock = std::chrono::steady_clock;
using std::popcount;

struct Cost { int debt, fixed; };
struct Option { Word bases; int debtChange, fixedCharge; };
struct Budget { std::vector<Cost> won, lost; };
struct Exhausted { const char* reason; };

struct Game {
    int k, m = 0;
    Word full, crossing = 0;
    std::vector<Word> induced, triples, matchings;
    std::vector<unsigned> subsets;
    std::array<std::array<Word,9>,9> edge{};
    std::vector<std::array<std::array<Word,256>,5>> perms;
    std::unordered_map<Word,Word> canonicalMasks;
    std::unordered_map<Word,int> packed, vertexCovers, cutCovers;
    std::unordered_map<Word,bool> coverTests;
    std::unordered_map<Word,std::vector<Option>> options;
    std::unordered_map<Word,Budget> records;
    Clock::time_point deadline;
    std::uint64_t ticks = 0, calls = 0, winningReturns = 0;
    int deepest = 0;

    Game(int order, int seconds) : k(order), induced(1u<<k), deadline(Clock::now()+std::chrono::seconds(seconds)) {
        std::vector<std::pair<Word,unsigned>> partial{{0,0}};
        for (int i=0;i<k;++i) for (int j=i+1;j<k;++j) {
            Word bit = Word{1}<<m++;
            edge[i][j]=edge[j][i]=bit;
            unsigned ends=(1u<<i)|(1u<<j);
            if (i<k/2 && j>=k/2) crossing|=bit;
            for (unsigned s=0;s<induced.size();++s)
                if ((s&ends)==ends) induced[s]|=bit;
            for (size_t t=0,len=partial.size();t<len;++t) {
                auto [mask,used]=partial[t];
                if (!(ends&used)) partial.emplace_back(mask|bit,used|ends);
            }
        }
        full=(Word{1}<<m)-1;
        for (auto [h,u]:partial) if (h) matchings.push_back(h);
        std::stable_sort(matchings.begin(),matchings.end(),[](Word a,Word b){return popcount(a)>popcount(b);});
        for (unsigned s=0;s<induced.size();++s) {
            if (popcount(s)==3) triples.push_back(induced[s]);
            if (popcount(s)>=2) subsets.push_back(s);
        }
        std::stable_sort(subsets.begin(),subsets.end(),[](unsigned a,unsigned b){return popcount(a)>popcount(b);});
        std::vector<int> p(k);
        std::iota(p.begin(),p.end(),0);
        do {
            do {
                std::array<Word,40> image{};
                int t=0;
                for (int i=0;i<k;++i) for (int j=i+1;j<k;++j)
                    image[t++]=edge[p[i]][p[j]];
                auto &lut=perms.emplace_back();
                for (unsigned j=0;j<5;++j) {
                    lut[j][0]=0;
                    for (unsigned x=1;x<256;++x)
                        lut[j][x]=lut[j][x&(x-1)]|image[8*j+std::countr_zero(x)];
                }
            } while (std::next_permutation(p.begin()+k/2,p.end()));
        } while (std::next_permutation(p.begin(),p.begin()+k/2));
    }

    void tick() {
        if ((++ticks & 4095)!=0) return;
        if (Clock::now()>=deadline) throw Exhausted{"wall-clock limit"};
        if (canonicalMasks.size()+cutCovers.size()+vertexCovers.size()+
            records.size()+options.size()>3000000) throw Exhausted{"three-million-key limit"};
    }

    Word canonical(Word h) {
        if (auto it=canonicalMasks.find(h);it!=canonicalMasks.end()) return it->second;
        Word best=h;
        for (auto &p:perms)
            best=std::min(best,p[0][h&255]|p[1][h>>8&255]|p[2][h>>16&255]|
                               p[3][h>>24&255]|p[4][h>>32]);
        canonicalMasks[h]=best;
        return best;
    }

    int pack(Word h) {
        tick();
        if (auto it=packed.find(h);it!=packed.end()) return it->second;
        int upper=popcount(h)/3;
        for (Word t:triples) if ((t&h)==t) {
            Word e=t&-t;
            int best=0;
            for (Word u:triples) if ((u&e) && (u&h)==u) {
                best=std::max(best,1+pack(h^u));
                if (best==upper) return packed[h]=best;
            }
            return packed[h]=std::max(best,pack(h^e));
        }
        return packed[h]=0;
    }

    bool canCover(Word h,int limit) {
        tick();
        if (limit<0 || popcount(h)-limit>k*k/4) return false;
        auto [cut,fresh]=cutCovers.try_emplace(h,m);
        if (fresh) {
            for (unsigned s=0;s<induced.size()/2;++s)
                cut->second=std::min(cut->second,popcount(h&(induced[s]|induced[induced.size()-1-s])));
        }
        if (cut->second<=limit) return true;
        if (pack(h)>limit) return false;
        Word key=(h<<6)|static_cast<unsigned>(limit);
        if (auto it=coverTests.find(key);it!=coverTests.end()) return it->second;
        // Every triangle cover must delete one of the edges of a surviving triangle.
        for (Word t:triples) if ((t&h)==t) {
            for (Word bits=t;bits;bits&=bits-1)
                if (canCover(h^(bits&-bits),limit-1)) return coverTests[key]=true;
            return coverTests[key]=false;
        }
        return true;
    }

    int vc(Word h) {
        if (auto it=vertexCovers.find(h);it!=vertexCovers.end()) return it->second;
        int independent=0;
        for (unsigned s=0;s<induced.size();++s)
            if (!(induced[s]&h)) independent=std::max(independent,popcount(s));
        return vertexCovers[h]=k-independent;
    }

    const std::vector<Option>& moves(Word j) {
        auto [it,fresh]=options.try_emplace(j);
        if (fresh) for (Word mm:matchings) if ((mm&j)==mm)
            it->second.push_back({mm,vc(j^mm)-popcount(mm),vc((j^mm)&crossing)+popcount(mm&crossing)});
        return it->second;
    }

    bool win(Word h,int cap,Cost cost) {
        ++calls; tick();
        int r=m-popcount(h), nu=pack(h);
        deepest=std::max(deepest,r);
        if (2*(r+nu)>=m) return true;
        if (packed.size()>1500000) packed.clear();
        if (coverTests.size()>500000) coverTests.clear();
        if (cost.fixed>2*(r+nu) && !canCover(h,2*nu-cost.debt)) return false;
        auto &rec=records[(h<<4)|cap];
        for (auto b:rec.won) if (b.debt>=cost.debt && b.fixed>=cost.fixed) return true;
        for (auto b:rec.lost) if (b.debt<=cost.debt && b.fixed<=cost.fixed) return false;
        std::unordered_set<Word> seen;
        for (unsigned s:subsets) {
            int degree=popcount(s);
            Word local=h&induced[s];
            if (degree>cap || !local || !seen.insert(local).second) continue;
            bool ok=false;
            for (auto a:moves(local)) if (win(canonical(h^a.bases),degree,
                {cost.debt+a.debtChange,cost.fixed+a.fixedCharge})) {ok=true;break;}
            if (!ok) {
                std::erase_if(rec.lost,[&](Cost b){return b.debt>=cost.debt && b.fixed>=cost.fixed;});
                rec.lost.push_back(cost);
                return false;
            }
        }
        std::erase_if(rec.won,[&](Cost b){return b.debt<=cost.debt && b.fixed<=cost.fixed;});
        rec.won.push_back(cost);
        ++winningReturns;
        return true;
    }

    void save(const char* path) const {
        std::ofstream out(path);
        if (!out) throw std::runtime_error("cannot write certificate");
        std::vector<std::array<std::int64_t,4>> rows;
        for (auto &[key,r]:records) for (Cost c:r.won)
            rows.push_back({static_cast<std::int64_t>(key>>4),static_cast<int>(key&15),c.debt,c.fixed});
        std::sort(rows.begin(),rows.end());
        for (auto s:rows) out<<s[0]<<' '<<s[1]<<' '<<s[2]<<' '<<s[3]<<'\n';
        if (!out) throw std::runtime_error("certificate write failed");
    }
};

int main(int argc,char **argv) {
    if (argc<3 || argc>4) return 2;
    int k=std::stoi(argv[1]), seconds=std::stoi(argv[2]);
    if (k<2 || k>9 || seconds<=0) return 2;
    Game g(k,seconds);
    int status=0;
    try {
        bool yes=g.win(g.full,k,{0,g.m-popcount(g.crossing)});
        std::cout<<"order "<<k<<" root "<<(yes?"WIN":"LOSS")<<"\n";
        if (yes && argc==4) g.save(argv[3]);
    } catch (const Exhausted &e) {
        status=3;
        std::cout<<"order "<<k<<" INCONCLUSIVE ("<<e.reason<<") ";
    }
    std::cout<<"calls="<<g.calls<<" completed_winning_states="<<g.winningReturns
             <<" residual_cap_keys="<<g.records.size()<<" max_removed="<<g.deepest
             <<" packing_cache="<<g.packed.size()<<" cover_cache="<<g.coverTests.size()<<'\n';
    return status;
}
