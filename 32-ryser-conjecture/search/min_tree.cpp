#include "min_queries.hpp"

bool tree(std::vector<Row>& board,int cap,int& budget,int depth,std::ostream& out) {
    if(!budget || board.size()>=63 || !depth)return false;
    --budget;
    Node n(board,cap);
    if(n.total>64)return false;
    Queries q(n);
    if(!q.answer)return false;
    out<<'[';n.writeQuery(out,q.answer);out<<",[";
    bool first=true;
    for(auto& c:n.candidates)if(!(q.answer&c.vertices)){
        if(!first)out<<',';first=false;
        out<<"[[";
        for(int i=0;i<6;i++){if(i)out<<',';out<<c.row[i];}
        out<<"],";
        board.push_back(c.row);
        bool ok=tree(board,cap,budget,depth-1,out);
        board.pop_back();
        if(!ok)return false;
        out<<']';
    }
    out<<"]]";
    return true;
}

int main(){
    int id,cap,limit,depth;
    while(std::cin>>id>>cap>>limit>>depth){
        std::vector<Row> board(6);
        for(auto& r:board) for(int& v:r)std::cin>>v;
        if(!std::cin || cap<1 || cap>4 || limit<1 || depth<1)return 2;
        int budget=limit;
        std::ostringstream proof;
        bool ok=tree(board,cap,budget,depth,proof);
        std::cout<<id<<' '<<limit-budget<<' '<<(ok?proof.str():"null")<<std::endl;
    }
}
