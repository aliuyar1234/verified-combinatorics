// Shared enumeration of triangle-free oriented graphs of orders one to six.
#pragma once
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>

using Order = std::array<int, 6>;
using Graph = std::array<Order, 6>;
const Order identity{0,1,2,3,4,5};
std::array<std::vector<Order>,7> permutations;
std::array<std::vector<int>,7> representatives, canonical;
int pow3(int n) { int a=1; while(n-->0) a*=3; return a; }
int code(const Graph& g, const Order& p, int n) {
    int x=0;
    for (int i=n-2;i>=0;--i)
        for (int j=n-1;j>i;--j) x=3*x+g[p[i]][p[j]];
    return x;
}
Graph decode(int x,int n) {
    Graph g{};
    for(int i=0;i<n;++i) for(int j=i+1;j<n;++j) {
        int d=x%3; x/=3; g[i][j]=d; g[j][i]=(3-d)%3;
    }
    return g;
}
void enumerate(int n) {
    Order p=identity;
    do { permutations[n].push_back(p); } while(std::next_permutation(p.begin(),p.begin()+n));
    canonical[n].assign(pow3(n*(n-1)/2),-1);
    for(int h: representatives[n-1]) for(int ext=0;ext<pow3(n-1);++ext) {
        Graph g=decode(h,n-1);
        for(int i=0,e=ext;i<n-1;++i,e/=3) {
            g[i][n-1]=e%3; g[n-1][i]=(3-e%3)%3;
        }
        if(canonical[n][code(g,identity,n)]>=0) continue;
        bool cyclic=false;
        for(int i=0;i<n-1;++i) for(int j=0;j<n-1;++j)
            cyclic |= g[n-1][i]==1 && g[i][j]==1 && g[j][n-1]==1;
        if(cyclic) continue;
        int best=code(g,identity,n);
        for(auto& q:permutations[n]) best=std::min(best,code(g,q,n));
        representatives[n].push_back(best);
        for(auto& q:permutations[n]) canonical[n][code(g,q,n)]=best;
    }
    std::sort(representatives[n].begin(),representatives[n].end());
}
