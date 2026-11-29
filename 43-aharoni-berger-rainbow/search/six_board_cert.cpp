// Generate a refutation tree for five pinned permutations and an identity row.
// The Lean checker verifies every branch, including those discarded for collisions.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
using Word = uint64_t;
using Row = array<int, 7>;
using Reasons = array<array<array<Word, 7>, 7>, 5>;
array<Row, 5> values, inverseRow;
vector<Word> tape;
int observations[5];
int code(int c, int x, int y) { return 49*c + 7*x + y; }
Word conflict(int a, int b) { return 3*(245*a+b)+1; }

void completions(int c, int missing, int left, int right, Reasons &why) {
  if (c == 5) {
    for (int x=0; x<7; ++x) if (!(left>>x&1))
      for (int y=0; y<7; ++y) if (!(right>>y&1) && !why[missing][x][y]) {
        unsigned free = 127 & ~(left | right | (1<<x) | (1<<y));
        if (!free) continue;
        Word xs=0, ys=0;
        for (int i=4; i>=0; --i) {
          int pos = i==missing ? x : observations[i];
          xs = 7*xs + pos;
          ys = 7*ys + (i==missing ? y : values[i][pos]);
        }
        why[missing][x][y] = 3*(countr_zero(free) + 7*xs + 117649*ys)+2;
      }
    return;
  }
  if (c == missing) return completions(c+1,missing,left,right,why);
  for (int x=0; x<7; ++x) {
    int y=values[c][x];
    if (y<0 || (left>>x&1) || (right>>y&1)) continue;
    observations[c]=x;
    completions(c+1,missing,left|(1<<x),right|(1<<y),why);
  }
}

size_t search() {
  Reasons why{};
  for (int c=0; c<5; ++c) {
    for (int x=0; x<7; ++x) for (int y=0; y<7; ++y) {
      int v=values[c][x], u=inverseRow[c][y];
      if (v>=0 && v!=y)
        why[c][x][y]=conflict(code(c,x,y),code(c,x,v));
      else if (u>=0 && u!=x)
        why[c][x][y]=conflict(code(c,x,y),code(c,u,y));
    }
    completions(0,c,0,0,why);
  }
  int query=-1,best=8;
  for (int q=0;q<70;++q) {
    int c=q/7%5, v=q%7;
    if ((q<35 ? values[c][v] : inverseRow[c][v])>=0) continue;
    int count=0;
    for (int k=0;k<7;++k) count+= !why[c][q<35?v:k][q<35?k:v];
    if (count<best) {query=q; best=count;}
  }
  if (query<0) throw runtime_error("unresolved complete board");
  size_t start=tape.size();
  tape.resize(start+8);
  tape[start]=3*query;
  int c=query/7%5;
  for (int k=0;k<7;++k) {
    int x=query<35?query%7:k, y=query<35?k:query%7;
    tape[start+1+k]=tape.size();
    if (auto w=why[c][x][y]) tape.push_back(w);
    else {
      values[c][x]=y; inverseRow[c][y]=x;
      search();
      values[c][x]=inverseRow[c][y]=-1;
    }
  }
  return start;
}

int main(int argc,char **argv) {
  if (argc!=2 || string(argv[1]).size()!=5) return 1;
  for (int c=0;c<5;++c) {
    int y=argv[1][c]-'0';
    if (y<0||y>6) return 1;
    values[c].fill(-1); inverseRow[c].fill(-1);
    values[c][c]=y; inverseRow[c][y]=c;
  }
  search();
  for (auto w:tape) cout<<w<<'\n';
}
