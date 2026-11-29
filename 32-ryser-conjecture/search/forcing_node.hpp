#pragma once
// Bounded proof search. Output is independently replayed from the frozen Lean definitions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using Row = std::array<int,6>;
using Mask = uint64_t;
struct Candidate { Row row; Mask vertices; };

struct Node {
    const std::vector<Row>& rows;
    int cap,total=0;
    Row sizes{},offsets{};
    Mask allRows;
    std::array<std::vector<Mask>,6> equal;
    std::vector<Candidate> candidates;

    Node(const std::vector<Row>& board,int k) : rows(board),cap(k),allRows((Mask(1)<<board.size())-1) {
        for(const auto &x:rows) for(int i=0;i<6;i++) sizes[i]=std::max(sizes[i],x[i]+1);
        for(int i=0;i<6;i++){
            offsets[i]=total; total+=sizes[i];
            equal[i].resize(sizes[i]+1);
            for(size_t j=0;j<rows.size();j++) equal[i][rows[j][i]]|=Mask(1)<<j;
        }
        if(total<=64) enumerate(0,{},{},0);
    }

    void enumerate(int i,Row x,std::array<Mask,6> count,Mask used) {
        for(int v=0;v<=sizes[i];v++) {
            Mask hit=equal[i][v];
            if(count[cap]&hit) continue;
            Mask nextUsed=used|(v<sizes[i] ? Mask(1)<<(offsets[i]+v) : 0);
            x[i]=v;
            if(i==5){
                if((count[1]|hit)==allRows) candidates.push_back({x,nextUsed});
                continue;
            }
            auto next=count;
            for(int t=cap;t>1;t--) next[t]|=count[t-1]&hit;
            next[1]|=hit;
            enumerate(i+1,x,next,nextUsed);
        }
    }

    bool transversal(const std::vector<Mask>& required,Mask chosen,int d,Mask &answer) const {
        Mask missing=0;
        for(Mask m:required) if(!(chosen&m)){
            if(!m) return false;
            if(!missing || __builtin_popcountll(m)<__builtin_popcountll(missing)) missing=m;
        }
        if(!missing){answer=chosen;return true;}
        if(!d)return false;
        for(;missing;missing&=missing-1)
            if(transversal(required,chosen|(missing&-missing),d-1,answer)) return true;
        return false;
    }

    std::vector<Mask> oldMasks() const {
        std::vector<Mask> old;
        for(const auto &x:rows) {
            Mask m=0;
            for(int i=0;i<6;i++)m|=Mask(1)<<(offsets[i]+x[i]);
            old.push_back(m);
        }
        return old;
    }

    bool immediateCover(const std::vector<Mask>& old, Mask& q) const {
        auto required=old;
        // Each new uncovered pattern is a necessary constraint for a one-step closure.
        while(transversal(required,0,5,q)) {
            Mask missing=0;
            int weight=7;
            for(auto &x:candidates) if(!(x.vertices&q)){
                int w=__builtin_popcountll(x.vertices);
                if(w<weight){weight=w;missing=x.vertices;}
            }
            if(weight==7)return true;
            required.push_back(missing);
        }
        return false;
    }

    Mask query() const {
        auto old=oldMasks();
        Mask q=0;
        if(immediateCover(old,q))return q;
        auto score=[&](Mask s){
            int misses=0;
            for(Mask x:old) if(!(x&s)) misses+=int(candidates.size())+1;
            for(auto &x:candidates) misses+=!(x.vertices&s);
            return misses;
        };
        // A feasible starting query is available because these are partial boards.
        if(!transversal(old,0,5,q)) {
            std::cerr<<"candidate counterexample (needs independent verification)\n";
            for(const auto &row:rows) {
                for(int i=0;i<6;i++) std::cerr<<(i?" ":"")<<row[i];
                std::cerr<<'\n';
            }
            std::exit(3);
        }
        while(__builtin_popcountll(q)<5){
            int best=INT32_MAX,idx=-1;
            for(int j=0;j<total;j++) if(!(q>>j&1)){
                int s=score(q|(Mask(1)<<j)); if(s<best){best=s;idx=j;}
            }
            q|=Mask(1)<<idx;
        }
        for(;;) {
            Mask best=q;
            int value=score(q);
            for(Mask bits=q;bits;bits&=bits-1) {
                Mask small=q^(bits&-bits);
                for(int j=0;j<total;j++)if(!(q>>j&1)){
                    Mask alt=small|(Mask(1)<<j);
                    int s=score(alt);
                    if(s<value){best=alt;value=s;}
                }
            }
            if(best==q)return q;
            q=best;
        }
    }

    void writeQuery(std::ostream &o,Mask q) const {
        o<<'[';
        bool first=true;
        for(int i=0;i<6;i++)for(int j=0;j<sizes[i];j++)if(q>>(offsets[i]+j)&1) {
            if(!first)o<<',';first=false;o<<'['<<i<<','<<j<<']';
        }
        o<<']';
    }
};

