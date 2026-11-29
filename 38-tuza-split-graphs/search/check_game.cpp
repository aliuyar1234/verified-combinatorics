// Verify a winning table without igraph, an optimizer, or the search implementation.
// Input rows: residual clique edge mask, maximum next degree, debt, cut-cover cost.
#include "game.hpp"

struct TableChecker : Checker {
    using Checker::Checker;
    bool covered(State s) {
        Mask h=canonical(s.h);
        if (2*(m-popcount(h)+pack(h)) >= m) return true;
        auto it=table.find(h);
        if (it == table.end()) return false;
        for (State z:it->second)
            if (z.cap>=s.cap && z.debt>=s.debt && z.fixed>=s.fixed) return true;
        return false;
    }

    void check(const char *file) {
        std::ifstream in(file);
        if (!in) throw std::runtime_error("cannot open certificate");
        std::vector<State> states;
        for (State s; in >> s.h >> s.cap >> s.debt >> s.fixed;) {
            if ((s.h & ~full) || s.cap<0 || s.cap>k) throw std::runtime_error("bad state");
            s.h=canonical(s.h);
            table[s.h].push_back(s);
            states.push_back(s);
        }
        if (!in.eof()) throw std::runtime_error("invalid input");
        if (!covered({full,k,0,m-popcount(cross)})) throw std::runtime_error("missing root");
        for (State s:states) {
            const int r=m-popcount(s.h), lower=r+pack(s.h);
            if (2*lower>=m) continue;
            if (s.fixed>2*lower && 2*r+s.debt+tri_cover(s.h)>2*lower)
                throw std::runtime_error("uncovered terminal case");
            for (Mask subset=0; subset<induced.size(); ++subset) {
                int degree=popcount(subset);
                Mask local=induced[subset] & s.h;
                if (!local || degree>s.cap) continue;
                ++branches;
                auto [it,added]=moves.try_emplace(local);
                if (added) {
                    matchings(local,(1u<<k)-1,0,it->second);
                    std::sort(it->second.begin(),it->second.end(),
                        [](Move a,Move b){return a.bases>b.bases;});
                }
                bool ok=false;
                for (Move move:it->second) {
                    if (covered({s.h ^ move.edges,degree,s.debt+move.general-move.bases,
                                 s.fixed+move.cut})) { ok=true; break; }
                }
                if (!ok) throw std::runtime_error("missing neighborhood transition");
            }
        }
        std::cout << "order " << k << ", " << states.size() << " states, "
                  << branches << " checked neighborhood transitions\n";
    }
};

int main(int argc,char **argv) {
    if (argc!=3) return 2;
    int k=std::stoi(argv[1]);
    if (k<0 || k>8) return 2;
    try { TableChecker(k).check(argv[2]); }
    catch (const std::exception &e) { std::cerr << e.what() << '\n'; return 1; }
}
