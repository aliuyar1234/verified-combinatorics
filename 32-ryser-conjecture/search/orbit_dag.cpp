// Emit the row-prefix quotient. A transition includes explicit maps from
// the target representative's rows and columns into the proposed extension.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Row=std::array<int,4>;
using Board=std::vector<Row>;
using Order=std::array<int,6>;
using Word=std::uint64_t;
constexpr Order id{0,1,2,3,4,5};
struct Iso{int target;Order sourceRows;Row sourceCols;};

std::pair<Word,Row> signature(const Board& b,const Order& rows){
    std::array<std::pair<int,int>,4> sorted{};
    for(int p=0;p<4;p++){
        int key=0,bit=0;
        for(int i=0;i<int(b.size());i++)for(int j=0;j<i;j++,bit++)
            if(b[rows[i]][p]==b[rows[j]][p])key|=1<<bit;
        sorted[p]={key,p};
    }
    std::sort(sorted.begin(),sorted.end());
    Word key=0;Row cols{};
    for(int j=0;j<4;j++){key=(key<<15)|sorted[j].first;cols[j]=sorted[j].second;}
    return {key,cols};
}

struct Layer{
    std::vector<Board> boards;
    std::unordered_map<Word,Iso> orbit;
    void add(const Board& b){
        int idx=boards.size();boards.push_back(b);
        Order p=id;
        do{
            auto [key,cols]=signature(b,p);
            Order inverse=id;
            for(int j=0;j<int(b.size());j++) inverse[p[j]]=j;
            auto [it,ok]=orbit.emplace(key,Iso{idx,inverse,cols});
            if(!ok && it->second.target!=idx)throw std::runtime_error("duplicate orbit");
        }while(std::next_permutation(p.begin(),p.begin()+b.size()));
    }
};

int main(int argc,char** argv){
    if(argc!=3)return 2;
    std::ifstream src(argv[1]);std::ofstream out(argv[2]);
    if(!src || !out)return 2;
    std::array<Layer,7> layers;
    std::string header,proof;
    while(src>>header>>proof){
        Board b(6);
        for(int i=0;i<6;i++)for(int p=0;p<4;p++)b[i][p]=header.at(6*i+p)-'0';
        layers[6].add(b);
    }
    layers[0].add({});
    for(int d=0;d<6;d++){
        auto& next=layers[d+1];
        int branches=0;
        for(auto b:layers[d].boards){
            for(const auto& row:b)for(int v:row)out<<v;
            out<<':';
            std::array<std::vector<int>,4> options;
            for(int p=0;p<4;p++)for(int v=0;v<=d;v++)
                if(v==d || std::any_of(b.begin(),b.end(),[&](Row a){return a[p]==v;}))
                    options[p].push_back(v);
            for(int w:options[0])for(int x:options[1])for(int y:options[2])for(int z:options[3]){
                Row child{w,x,y,z};
                if(std::any_of(b.begin(),b.end(),[&](Row a){
                    for(int p=0;p<4;p++)if(a[p]==child[p])return false;
                    return true;
                }))continue;
                b.push_back(child);
                auto [key,cols]=signature(b,id);
                if(!next.orbit.count(key)){
                    if(d==5)throw std::runtime_error("unaccounted full seed");
                    next.add(b);
                }
                const auto& route=next.orbit.at(key);
                Row actual{};
                for(int i=0;i<4;i++)actual[route.sourceCols[i]]=cols[i];
                out<<' '<<route.target<<',';
                for(int i:route.sourceRows)out<<i;
                for(int i:actual)out<<i;
                branches++;
                b.pop_back();
            }
            out<<'\n';
        }
        std::cout<<d<<" states "<<layers[d].boards.size()<<" transitions "<<branches<<'\n';
    }
}
