// Exact bounded-depth forcing over all queries on vertices observed so far.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using Row = std::array<int,6>;
using Mask = uint64_t;

struct Lookahead {
    int r,cap;
    uint64_t calls=0;

    bool select(const std::vector<Mask>& required,Mask selected,int budget,Mask& result) {
        Mask row=0;
        for(Mask x:required) if(!(x&selected)) {
            if(!x) return false;
            if(!row || __builtin_popcountll(x)<__builtin_popcountll(row)) row=x;
        }
        if(!row) { result=selected; return true; }
        if(!budget) return false;
        for(;row;row&=row-1) if(select(required,selected|(row & -row),budget-1,result)) return true;
        return false;
    }

    // Test whether some extension avoiding the chosen query survives the next round.
    bool extend(std::vector<Row>& rows,int depth,Mask query,const Row& sizes,const Row& offsets,
                int part,Row x,Mask used,std::vector<int>& overlaps,Mask& witness) {
        if(part==r) {
            for(int n:overlaps) if(n==0 || n>cap) return false;
            rows.push_back(x);
            bool good=depth==1 || survives(rows,depth-1);
            rows.pop_back();
            if(good) witness=used;
            return good;
        }
        for(int j=0;j<=sizes[part];j++) {
            Mask bit=j==sizes[part] ? 0 : Mask(1)<<(offsets[part]+j);
            if(bit&query) continue;
            bool viable=true;
            for(size_t k=0;k<rows.size();k++){
                overlaps[k]+=(rows[k][part]==j);
                if(overlaps[k]>cap || (part==r-1 && overlaps[k]==0)) viable=false;
            }
            x[part]=j;
            if(viable && extend(rows,depth,query,sizes,offsets,part+1,x,used|bit,overlaps,witness))
                return true;
            for(size_t k=0;k<rows.size();k++) overlaps[k]-=(rows[k][part]==j);
        }
        return false;
    }

    bool survives(std::vector<Row>& rows,int depth,Mask* closingQuery=nullptr) {
        calls++;
        Row sizes{},offsets{};
        for(auto x:rows) for(int i=0;i<r;i++) sizes[i]=std::max(sizes[i],x[i]+1);
        int total=0;
        for(int i=0;i<r;i++){ offsets[i]=total; total+=sizes[i]; }
        if(total>64) { std::cerr<<"mask capacity exceeded\n"; std::exit(2); }
        std::vector<Mask> required;
        for(auto x:rows){
            Mask row=0;
            for(int i=0;i<r;i++) row|=Mask(1)<<(offsets[i]+x[i]);
            required.push_back(row);
        }
        Mask q,w;
        while(select(required,0,r-1,q)) {
            std::vector<int> overlaps(rows.size(),0);
            if(!extend(rows,depth,q,sizes,offsets,0,{},0,overlaps,w)) {
                if(closingQuery) *closingQuery=q;
                return false;
            }
            required.push_back(w);
        }
        return true;
    }

};

int main(int argc,char** argv) {
    if(argc==1 || (argc==2 && std::string(argv[1])=="queries")) {
        int r,cap,depth,n;
        while(std::cin>>r>>cap>>depth>>n) {
            if(r<2 || r>6 || cap<1 || cap>r-2 || depth<1 || n<1) return 1;
            std::vector<Row> rows(n);
            for(auto &x:rows) for(int i=0;i<r;i++) std::cin>>x[i];
            Lookahead search{r,cap};
            Mask q=0;
            bool live=search.survives(rows,depth,&q);
            std::cout<<int(live);
            if(argc==2) std::cout<<' '<<q;
            std::cout<<std::endl;
        }
        return 0;
    }
    if(argc!=6) return 1;
    int r=atoi(argv[1]),cap=atoi(argv[2]),depth=atoi(argv[3]),start=atoi(argv[4]),count=atoi(argv[5]);
    if((r!=5 && r!=6) || cap<1 || cap>r-2 || depth<1 || start<0 || count<1) return 1;
    std::string line;
    int index=-1,open=0,closed=0;
    while(std::getline(std::cin,line)) if(line.rfind("survivor ",0)==0) {
        index++;
        if(index<start) continue;
        if(index-start>=count) break;
        std::vector<Row> rows(r);
        std::istringstream s(line.substr(9));
        for(int col=0;col<r-2;col++) {
            std::string token;
            s>>token;
            if(token!="[") return 2;
            int label=0;
            while(s>>token && token!="]") {
                int mask=std::stoi(token);
                for(int i=0;i<r;i++) if(mask&(1<<i)) rows[i][col]=label;
                label++;
            }
        }
        for(int i=0;i<r;i++) rows[i][r-2]=rows[i][r-1]=i;
        Lookahead search{r,cap};
        Mask closing=0;
        bool survives=search.survives(rows,depth,&closing);
        if(survives) open++; else closed++;
        std::cout<<index<<' '<<(survives?"open":"closed")<<' '<<search.calls<<' '<<closing<<std::endl;
    }
    std::cout<<"total open "<<open<<" closed "<<closed<<std::endl;
}
