// Rule out completions of a pinned rainbow against a diagonal last row.
// Every other row has its prescribed size on arbitrary vertex sets.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Edge = std::pair<int,int>;
using Board = std::array<Mask,64>;
static Mask bit(int i) { return Mask(1) << i; }

class Search {
  int colors, width, diagonal;
  bool simple, lookahead;
  std::ofstream certificate;
  unsigned nextWord = 0;
  std::array<std::vector<Edge>,7> rows;
  std::array<Mask,7> left{}, right{};
  struct BudgetReached {};
  std::uint64_t limit, nodes = 0;
  int deepest = 0;

  void add(int c, int x, int y) {
    if ((left[c] & bit(x)) || (right[c] & bit(y)))
      throw std::logic_error("repeated endpoint in row");
    rows[c].emplace_back(x,y);
    left[c] |= bit(x);
    right[c] |= bit(y);
  }
  void remove(int c, int x, int y) {
    rows[c].pop_back();
    left[c] ^= bit(x);
    right[c] ^= bit(y);
  }

  // A new edge must meet every rainbow of all the other colors.
  void restrictCells(int c, int omitted, Mask l, Mask r, int nLeft, Board &cells) {
    if (c == colors) {
      for (int x=0; x<=nLeft; ++x)
        if (!(l & bit(x))) cells[x] &= r;
      return;
    }
    if (c == omitted) {
      restrictCells(c+1,omitted,l,r,nLeft,cells);
      return;
    }
    for (auto [x,y] : rows[c])
      if (!(l & bit(x)) && !(r & bit(y)))
        restrictCells(c+1,omitted,l|bit(x),r|bit(y),nLeft,cells);
  }

  // Slot zero in Lean is the most recently inserted edge. All witness slots
  // refer to known rows except the omitted row, where slot zero is the new cell.
  bool witness(int c, int omit, Mask l, Mask r, unsigned code, unsigned &out) {
    if (c == colors) { out = 2*(code+1); return true; }
    if (c == omit) return witness(c+1,omit,l,r,code,out);
    for (unsigned i=0; i<rows[c].size(); ++i) {
      auto [x,y] = rows[c][rows[c].size()-1-i];
      if (!(l & bit(x)) && !(r & bit(y)) &&
          witness(c+1,omit,l|bit(x),r|bit(y),code|(i<<(3*c)),out)) return true;
    }
    return false;
  }

  struct Plan {
    int chosen = -1;
    Mask chosenLeft = 0, chosenRight = 0;
    std::vector<Edge> branches;
  };

  Plan plan(int nLeft, int nRight, bool predict) {
    Plan result;
    auto &[chosen,chosenLeft,chosenRight,branches] = result;
    int best = std::numeric_limits<int>::max();
    for (int c=0; c<colors-1; ++c) {
      if (int(rows[c].size()) == width) continue;
      Board cells{};
      for (int x=0; x<=nLeft; ++x)
        if (!(left[c] & bit(x)))
          cells[x] = (bit(nRight+1)-1) & ~right[c];
      if (simple)
        for (const auto &row : rows)
          for (auto [x,y] : row) cells[x] &= ~bit(y);
      restrictCells(0,c,0,0,nLeft,cells);

      // With the left cover fixed, each right vertex eliminates a
      // disjoint set of cells. Taking the largest column weights is exact.
      // Score a surviving cell by a one-step estimate of its subtree.
      std::array<std::array<int,64>,64> cost{};
      if (predict) {
        for (int x=0; x<=nLeft; ++x)
          for (Mask ys=cells[x]; ys; ys&=ys-1) {
            int y = std::countr_zero(ys);
            add(c,x,y);
            auto child = plan(std::max(nLeft,x+1),std::max(nRight,y+1),false);
            remove(c,x,y);
            int degree = child.branches.size();
            cost[x][y] = 1 + 8*degree + degree*degree;
          }
      }

      // A cover of width-1 named vertices cannot meet all edges of a row.
      // Cover its known edges. Every possible new edge outside the cover is
      // then a necessary branch. The last label on each shore represents any
      // fresh vertex, and is never used in the cover.
      Mask relevant = left[c];
      for (int x=0; x<nLeft; ++x)
        if (cells[x]) relevant |= bit(x);
      for (Mask coverL=relevant;; coverL=(coverL-1)&relevant) {
        int spare = width - 1 - std::popcount(coverL);
        Mask coverR = 0;
        for (auto [x,y] : rows[c])
          if (!(coverL & bit(x))) coverR |= bit(y);
        spare -= std::popcount(coverR);
        if (spare >= 0) {
          std::array<int,64> degree{};
          for (int x=0; x<=nLeft; ++x)
            if (!(coverL & bit(x)))
              for (Mask ys=cells[x]&~coverR; ys; ys&=ys-1)
                degree[std::countr_zero(ys)] += predict ? cost[x][std::countr_zero(ys)] : 1;
          for (int k=0; k<spare; ++k) {
            auto pivot = std::max_element(degree.begin(),degree.begin()+nRight);
            if (!*pivot) break;
            *pivot = 0;
            coverR |= bit(int(pivot-degree.begin()));
          }
          int score = 0;
          for (int y=0; y<=nRight; ++y) score += degree[y];
          if (score < best) {
            best = score;
            chosen = c;
            chosenLeft = coverL;
            chosenRight = coverR;
            branches.clear();
            for (int x=0; x<=nLeft; ++x)
              if (!(coverL & bit(x)))
                for (Mask ys=cells[x]&~coverR; ys; ys&=ys-1)
                  branches.emplace_back(x,std::countr_zero(ys));
          }
        }
        if (chosen >= 0 && branches.empty()) break;
        if (!coverL) break;
      }
      if (chosen >= 0 && branches.empty()) break;
    }
    if (chosen < 0) throw std::runtime_error("surviving complete family");
    return result;
  }

  unsigned visit(int nLeft, int nRight, int depth) {
    if (limit && nodes == limit) throw BudgetReached{};
    ++nodes;
    deepest = std::max(deepest,depth);
    auto result = plan(nLeft,nRight,false);
    if (lookahead && !result.branches.empty()) result = plan(nLeft,nRight,true);
    auto &[chosen,chosenLeft,chosenRight,branches] = result;
    unsigned start = nextWord;
    if (certificate.is_open()) nextWord += 4+nLeft;
    std::array<std::array<unsigned,64>,64> entries{};
    for (auto [x,y] : branches) {
      add(chosen,x,y);
      entries[x][y] = 2*visit(std::max(nLeft,x+1),std::max(nRight,y+1),depth+1)+1;
      remove(chosen,x,y);
    }
    if (certificate.is_open()) {
      certificate << start << ' ' << chosen << ' ' << chosenLeft << ' ' << chosenRight
                  << ' ' << nLeft << ' ' << nRight;
      for (int x=0; x<=nLeft; ++x) {
        for (int y=0; y<=nRight; ++y) {
          auto &value = entries[x][y];
          if (!value && !(chosenLeft & bit(x)) && !(chosenRight & bit(y)) &&
              !(left[chosen] & bit(x)) && !(right[chosen] & bit(y))) {
            bool duplicate = false;
            if (simple)
              for (const auto &row : rows)
                duplicate |= std::find(row.begin(),row.end(),Edge{x,y}) != row.end();
            if (!duplicate && !witness(0,chosen,bit(x),bit(y),0,value))
              throw std::logic_error("missing certificate witness");
          }
          certificate << ' ' << value;
        }
      }
      certificate << '\n';
    }
    return start;
  }

public:
  Search(int order, bool mixed, bool predict, const char *path, std::uint64_t budget = 0) :
      colors(mixed ? order-1 : order), width(mixed ? order-1 : order+1),
      diagonal(mixed ? order : order+1), simple(mixed), lookahead(predict), limit(budget) {
    if (path) {
      certificate.exceptions(std::ios::badbit | std::ios::failbit);
      certificate.open(path);
    }
  }

  void run(const std::string &xs, const std::string &ys) {
    if (xs.size() != unsigned(colors-1) || xs.size()!=ys.size())
      throw std::runtime_error("wrong anchor size");
    int nl=diagonal, nr=diagonal;
    Mask l=0,r=0;
    for (int j=0; j<diagonal; ++j) add(colors-1,j,j);
    for (int c=0; c<colors-1; ++c) {
      auto label = [](char ch) {
        if (ch >= '0' && ch <= '9') return int(ch-'0');
        if (ch >= 'A' && ch <= 'Z') return int(ch-'A')+10;
        return -1;
      };
      int x=label(xs[c]), y=label(ys[c]);
      if (x<0 || x>=diagonal+colors-1 || y<0 || y>=diagonal+colors-1 || (l&bit(x)) || (r&bit(y)) ||
          (simple && x==y && x<diagonal))
        throw std::runtime_error("invalid anchor");
      l|=bit(x); r|=bit(y);
      nl=std::max(nl,x+1); nr=std::max(nr,y+1);
      add(c,x,y);
    }
    if (((l|r)&(bit(diagonal)-1)) != bit(diagonal)-1)
      throw std::runtime_error("anchor already extends");
    bool closed = true;
    try {
      visit(nl,nr,0);
    } catch (const BudgetReached &) {
      closed = false;
    }
    std::cout << xs << ' ' << ys << ' ' << nodes << ' ' << deepest;
    if (limit) std::cout << (closed ? " closed" : " capped");
    std::cout << '\n';
  }
};

int main(int argc, char **argv) {
  if (argc<4 || argc>6) return 2;
  std::string mode = argv[1];
  if (mode=="mixed7" || mode=="offboard7") {
    if (argc!=5) return 2;
    std::uint64_t budget = 0;
    std::string value = argv[4];
    auto result = std::from_chars(value.data(),value.data()+value.size(),budget);
    if (result.ec!=std::errc{} || result.ptr!=value.data()+value.size() || !budget) return 2;
    Search(7,mode=="mixed7",false,nullptr,budget).run(argv[2],argv[3]);
    return 0;
  }
  if (mode!="mixed" && mode!="six")
    return 2;
  if (argc>=5 && std::string(argv[4])!="lookahead" && std::string(argv[4])!="greedy")
    return 2;
  Search(6,mode=="mixed", argc>=5 && std::string(argv[4])=="lookahead",
         argc==6 ? argv[5] : nullptr).run(argv[2],argv[3]);
}
