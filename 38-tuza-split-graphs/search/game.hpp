#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Mask = std::uint32_t;
using std::popcount;
struct State { Mask h; int cap, debt, fixed; };
struct Move { Mask edges; int bases, general, cut; };

struct Checker {
    int k, m = 0;
    Mask full, cross = 0;
    std::array<std::array<Mask, 8>, 8> edge{};
    std::vector<Mask> induced, triangles;
    std::vector<std::array<std::array<Mask, 256>, 4>> relabel;
    std::unordered_map<Mask,Mask> representatives;
    std::unordered_map<Mask,int> packing, covering, vertices;
    std::unordered_map<Mask,std::vector<State>> table;
    std::unordered_map<Mask,std::vector<Move>> moves;
    std::uint64_t branches = 0;

    explicit Checker(int order) : k(order), induced(1u << k) {
        for (int a=0; a<k; ++a) for (int b=a+1; b<k; ++b) {
            Mask bit = 1u << m++;
            edge[a][b] = edge[b][a] = bit;
            if (a < k/2 && b >= k/2) cross |= bit;
            for (Mask s=0; s<induced.size(); ++s)
                if ((s & (1u<<a)) && (s & (1u<<b))) induced[s] |= bit;
        }
        full = (1u << m)-1;
        for (Mask s=0; s<induced.size(); ++s)
            if (popcount(s)==3) triangles.push_back(induced[s]);
        // Enumerate every permutation within each side. Byte tables accelerate
        // taking the minimum over this orbit; no graph-isomorphism oracle is used.
        std::vector<int> p(k);
        std::iota(p.begin(),p.end(),0);
        do {
            do {
                std::array<Mask,32> bits{};
                int i=0;
                for (int a=0; a<k; ++a) for (int b=a+1; b<k; ++b)
                    bits[i++] = edge[p[a]][p[b]];
                auto &lut = relabel.emplace_back();
                for (int j=0; j<4; ++j) {
                    lut[j][0]=0;
                    for (unsigned x=1; x<256; ++x)
                        lut[j][x]=lut[j][x&(x-1)] | bits[8*j+std::countr_zero(x)];
                }
            } while (std::next_permutation(p.begin()+k/2,p.end()));
        } while (std::next_permutation(p.begin(),p.begin()+k/2));
    }

    Mask canonical(Mask h) {
        if (auto it=representatives.find(h); it!=representatives.end()) return it->second;
        Mask best=h;
        for (const auto &p:relabel) best=std::min(best,
            p[0][h&255] | p[1][(h>>8)&255] | p[2][(h>>16)&255] | p[3][h>>24]);
        representatives.emplace(h,best);
        return best;
    }

    int pack(Mask h) {
        if (auto it=packing.find(h); it!=packing.end()) return it->second;
        // At most one packed triangle uses the chosen edge. Otherwise skip it.
        for (Mask t:triangles) if ((t&h)==t) {
            Mask bit=t & -t;
            int best=pack(h ^ bit);
            for (Mask u:triangles) if ((u & bit) && (u&h)==u)
                best=std::max(best,1+pack(h ^ u));
            return packing[h]=best;
        }
        return packing[h]=0;
    }

    int tri_cover(Mask h) {
        if (auto it=covering.find(h); it!=covering.end()) return it->second;
        for (Mask t:triangles) if ((t&h)==t) {
            int best=m;
            for (Mask b=t; b; b&=b-1) best=std::min(best,1+tri_cover(h ^ (b & -b)));
            return covering[h]=best;
        }
        return covering[h]=0;
    }

    int vertex_cover(Mask h) {
        if (auto it=vertices.find(h); it!=vertices.end()) return it->second;
        int best=k;
        for (Mask s=0; s<induced.size(); ++s)
            if (!(h & induced[(induced.size()-1)^s])) best=std::min(best,popcount(s));
        return vertices[h]=best;
    }

    void matchings(Mask h, unsigned available, Mask chosen, std::vector<Move> &out) {
        if (!available) {
            if (chosen) out.push_back({chosen,popcount(chosen),vertex_cover(h ^ chosen),
                popcount(chosen & cross)+vertex_cover((h ^ chosen) & cross)});
            return;
        }
        int a=std::countr_zero(available);
        available ^= 1u<<a;
        matchings(h,available,chosen,out);
        for (unsigned others=available; others; others &= others-1) {
            int b=std::countr_zero(others);
            if (edge[a][b] & h) matchings(h,available^(1u<<b),chosen|edge[a][b],out);
        }
    }

};
