#include "forcing_node.hpp"

bool prove(std::vector<Row>&rows,int cap,int&budget,std::ostream&o) {
    if(budget==0 || rows.size()>=63) return false;
    budget--;
    Node n(rows,cap);
    if(n.total>64)return false;
    Mask q=n.query();
    o<<'[';n.writeQuery(o,q);o<<",[";bool first=true;
    for(auto &c:n.candidates)if(!(c.vertices&q)){
        if(!first)o<<',';first=false;
        o<<"[[";
        for(int i=0;i<6;i++){if(i)o<<',';o<<c.row[i];}
        o<<"],";
        rows.push_back(c.row);
        bool ok=prove(rows,cap,budget,o);
        rows.pop_back();
        if(!ok)return false;
        o<<']';
    }
    o<<"]]";
    return true;
}

int main(){
    int id,cap,limit;
    while(std::cin>>id>>cap>>limit) {
        std::vector<Row> rows(6);
        for(auto &x:rows)for(int &v:x)std::cin>>v;
        if(cap<1||cap>4||limit<1)return 1;
        int budget=limit;
        std::ostringstream cert;
        bool ok=prove(rows,cap,budget,cert);
        std::cout<<id<<' '<<limit-budget<<' '<<(ok?cert.str():"null")<<std::endl;
    }
}
