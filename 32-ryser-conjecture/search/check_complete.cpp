// Independent replay of the unrestricted certificate. No search-engine headers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Row = std::array<int,6>;
using Board = std::vector<Row>;
using Word = std::uint64_t;
const std::string alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

struct Replay {
    const std::string& code;
    std::ostream* expanded=nullptr;
    size_t offset=0;
    void node(Board& rows) {
        size_t n=rows.size();
        if(n>=63 || offset+5>code.size())throw std::runtime_error("incomplete tree");
        Row fresh{};
        for(const auto& x:rows)for(int p=0;p<6;p++)fresh[p]=std::max(fresh[p],1+x[p]);
        std::array<std::vector<Word>,6> equal;
        for(int p=0;p<6;p++){
            equal[p].resize(fresh[p]+1);
            for(size_t j=0;j<n;j++)equal[p][rows[j][p]]|=Word(1)<<j;
        }
        Row forbidden{};
        Word covered=0, all=(Word(1)<<n)-1;
        Word queryWord=0;
        unsigned children=0;
        for(int j=0;j<5;j++){
            auto symbol=alphabet.find(code[offset++]);
            if(symbol==std::string::npos)throw std::runtime_error("invalid symbol");
            int p=0,v=int(symbol);
            while(p<6 && v>=fresh[p])v-=fresh[p++];
            if(p==6 || v>=30)throw std::runtime_error("invalid query vertex");
            if(expanded && v>=16)throw std::runtime_error("packed query capacity");
            queryWord|=Word(p+8*v)<<(7*j);
            forbidden[p]|=1<<v;
            covered|=equal[p][v];
        }
        if(covered!=all)throw std::runtime_error("old row misses query");
        std::array<Word,7> future{};
        for(int p=5;p>=0;p--){
            future[p]=future[p+1];
            for(int v=0;v<fresh[p];v++)
                if(!(forbidden[p]>>v&1))future[p]|=equal[p][v];
        }
        Row witness{};
        auto fill=[&](auto&& self,int p,Word once,Word twice,Word thrice,Word four)->void{
            if(p==6){
                children++;
                rows.push_back(witness);
                node(rows);
                rows.pop_back();
                return;
            }
            for(int v=0;v<=fresh[p];v++){
                Word h=equal[p][v];
                if((v<fresh[p] && (forbidden[p]>>v&1)) || (four&h))continue;
                if((once|h|future[p+1])!=all)continue;
                witness[p]=v;
                self(self,p+1,once|h,twice|(once&h),thrice|(twice&h),four|(thrice&h));
            }
        };
        fill(fill,0,0,0,0,0);
        if(expanded){
            Word row=0;
            if(n>6)for(int p=0;p<6;p++){
                if(rows.back()[p]>=16)throw std::runtime_error("packed row capacity");
                row|=Word(rows.back()[p])<<(4*p);
            }
            if(children>=256)throw std::runtime_error("packed child capacity");
            *expanded<<' '<<std::hex<<row<<','<<queryWord<<','<<children;
        }
    }
};

// Represent each column by its 15 pairwise equalities.
int pairs(const Row& col) {
    int result=0,bit=0;
    for(int j=0;j<6;j++)for(int i=0;i<j;i++,bit++)
        if(col[i]==col[j])result|=1<<bit;
    return result;
}
Word key(std::array<int,4> x) {
    std::sort(x.begin(),x.end());
    Word code=0;
    for(int v:x)code=(code<<15)|v;
    return code;
}

int main(int argc,char**argv){
    if(argc!=2 && argc!=3)return 2;
    std::ofstream expanded;
    if(argc==3){expanded.open(argv[2]);if(!expanded)return 2;}
    std::ifstream input(argv[1]);
    if(!input)return 2;
    std::unordered_set<Word> accounted;
    std::string header,code;
    size_t boards=0,nodes=0;
    while(input>>header){
        if(header.size()!=36 || !(input>>code))throw std::runtime_error("bad record");
        Board rows(6);
        for(int i=0;i<6;i++)for(int p=0;p<6;p++){
            int v=header[6*i+p]-'0';
            if(v<0 || v>5 || (p>=4 && v!=i))throw std::runtime_error("invalid seed");
            rows[i][p]=v;
        }
        if(argc==3)expanded<<header;
        Replay replay{code,argc==3 ? &expanded : nullptr};
        replay.node(rows);
        if(replay.offset!=code.size())throw std::runtime_error("excess proof data");
        if(argc==3)expanded<<'\n';
        nodes+=code.size()/5;
        Row order{0,1,2,3,4,5};
        do{
            std::array<int,4> parts{};
            for(int p=0;p<4;p++){
                Row c{};
                for(int i=0;i<6;i++)c[i]=rows[order[i]][p];
                parts[p]=pairs(c);
            }
            accounted.insert(key(parts));
        }while(std::next_permutation(order.begin(),order.end()));
        boards++;
    }
    // All column partitions have a labelling in {0,...,5}.
    std::set<int> partitions;
    for(int number=0;number<46656;number++){
        int t=number;
        Row col{};
        for(int& x:col){x=t%6;t/=6;}
        partitions.insert(pairs(col));
    }
    std::vector<int> ps(partitions.begin(),partitions.end());
    size_t legal=0;
    for(size_t a=0;a<ps.size();a++)for(size_t b=a;b<ps.size();b++)
        for(size_t c=b;c<ps.size();c++)for(size_t d=c;d<ps.size();d++){
            if((ps[a]|ps[b]|ps[c]|ps[d])!=32767)continue;
            if(!accounted.count(key({ps[a],ps[b],ps[c],ps[d]})))
                throw std::runtime_error("uncovered seed");
            legal++;
        }
    std::cout<<boards<<" roots; "<<nodes<<" forcing nodes; "<<legal<<" sorted intersecting partition quadruples\n";
}
