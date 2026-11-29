// Filter one-edge traces by every projected seed on the enlarged board.
// Input: frontier size, then one id and six rows per live orbit, then boards
// to test (same format). Output: id followed by rejected trace indices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

using namespace std;
using Row = array<int,6>;
using Board = array<Row,6>;
using Core = array<int,4>;

// Bit (a,b) is set iff the two rows agree in this column.
int partKey(const Board& board, const Row& order, int col) {
    int key=0, bit=0;
    for(int a=0;a<6;a++) for(int b=0;b<a;b++,bit++)
        if(board[order[a]][col]==board[order[b]][col]) key |= 1<<bit;
    return key;
}
Row identity{0,1,2,3,4,5};
Board readBoard() {
    Board board{};
    for(auto& row:board) for(int& x:row) cin>>x;
    if(!cin) exit(2);
    return board;
}

int main(int argc,char** argv) {
    if(argc!=2) return 2;
    int cap=stoi(argv[1]), count;
    if(cap<1 || cap>4 || !(cin>>count)) return 2;
    set<Core> allowed;
    for(int i=0;i<count;i++) {
        int id; cin>>id;
        auto board=readBoard();
        Row order=identity;
        do {
            Core c{};
            for(int j=0;j<4;j++) c[j]=partKey(board,order,j);
            sort(c.begin(),c.end());
            allowed.insert(c);
        } while(next_permutation(order.begin(),order.end()));
    }
    int id;
    while(cin>>id) {
        auto board=readBoard();
        Row sizes{};
        int total=1;
        for(int j=0;j<6;j++) {
            for(auto& row:board) sizes[j]=max(sizes[j],row[j]+1);
            total*=sizes[j]+1;
        }
        vector<int> keys[6][6];
        for(int drop=0;drop<6;drop++) for(int j=0;j<6;j++) {
            for(int v=0;v<=sizes[j];v++) {
                Board changed=board;
                changed[drop][j]=v;
                keys[drop][j].push_back(partKey(changed,identity,j));
            }
        }
        cout<<id;
        int index=0;
        for(int code=0;code<total;code++) {
            Row x{};
            int t=code;
            for(int p=5;p>=0;p--) { x[p]=t%(sizes[p]+1); t/=sizes[p]+1; }
            bool legal=true;
            for(auto& row:board) {
                int n=inner_product(x.begin(),x.end(),row.begin(),0,plus<int>(),equal_to<int>());
                if(n==0 || n>cap) {legal=false;break;}
            }
            if(!legal) continue;
            for(int drop=0;drop<6;drop++) {
                Core core{};
                int used=0;
                for(int p=0;p<6;p++) {
                    int key=keys[drop][p][x[p]];
                    if(key && ++used<=4) core[used-1]=key;
                }
                if(used>4) continue;
                sort(core.begin(),core.end());
                if(!allowed.count(core)) {cout<<' '<<index;break;}
            }
            index++;
        }
        cout<<'\n';
    }
}
