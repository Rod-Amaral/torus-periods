// Finite checks for the paper on widths 81 and 243. MIT license.
// Build with g++ -std=c++20 -O3 -Wall -Wextra check.cpp -o check
#include <algorithm>
#include <array>
#include <deque>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;

using Tri = array<int,3>;
using Grid = array<Tri,3>;
using Menu = vector<Tri>;
constexpr Tri digits{0,1,2};
constexpr int inf = 100000;  // larger than all valid budgets
void require(bool ok){ if(!ok) throw logic_error("failed check"); }

void construction(){
    const int E[]={0,36,18,75,9,57,21,24,3};
    int pairs=0, triples=0;
    for(int i=0;i<9;i++) for(int j=i+1;j<9;j++){
        int q=gcd(9,j-i), v=E[j]-E[i];
        require(v%q==0 && v%(27*q)!=0);
        pairs++;
        for(int k=j+1;k<9;k++){
            int w=E[k]-E[i], M=9*gcd(81,gcd(v,w));
            require(81*(j-i)%M==0 && 81*(k-i)%M==0);
            require(((j-i)*w-(k-i)*v)%M!=0);
            triples++;
        }
    }
    require(pairs==36 && triples==84);
    cout<<"Construction: "<<pairs<<" pairs, "<<triples<<" triples\n";
}

int sum(Tri v){ return v[0]+v[1]+v[2]; }
Tri sorted(Tri v){ sort(v.begin(),v.end()); return v; }
int pack(Tri v){ v=sorted(v); return 100*v[0]+10*v[1]+v[2]; }
Tri unpack(int k){ return {k/100,k/10%10,k%10}; }
void uniqueOnly(Menu &m){
    sort(m.begin(),m.end());
    m.erase(unique(m.begin(),m.end()),m.end());
}
Menu expand(Menu m){
    for(auto &v:m) v=sorted(v);
    uniqueOnly(m);
    Menu result;
    for(auto v:m) do { result.push_back(v); } while(next_permutation(v.begin(),v.end()));
    return result;
}
int beam(const Grid &n,int i,int u,int r){
    return n[(i+1)%3][(u+r)%3]+n[(i+2)%3][(u+3-r)%3];
}

// Interned IDs are indices into a growing list. No hashes or truncations.
template<class Item> struct Pool {
    map<Item,int> id;
    deque<Item> values;
    int insert(const Item &v){
        auto [p,fresh]=id.emplace(v,(int)values.size());
        if(fresh) values.push_back(v);
        return p->second;
    }
    const Item& operator[](int i) const { return values.at(i); }
};
Pool<Menu> menus[5];  // menus[m] contains triples of m-states, in every order
Pool<Tri> states[6];  // an m-state, m >= 3, is a sorted triple of menu IDs
vector<int> weight[6];
int zeroState[6], zeroMenu[5];
int state(int m,Tri row){
    int id=states[m].insert(sorted(row));
    if(id==(int)weight[m].size()){
        int size=0;
        for(int j:row){
            int r=-1;
            for(auto t:menus[m-1][j]){
                int s=0;
                for(int v:t) s+=weight[m-1].at(v);
                if(r<0) r=s;
                require(r==s);
            }
            require(r>=0);
            size+=r;
        }
        weight[m].push_back(size);
    }
    return id;
}
int menu(int m,Menu choices){ return menus[m].insert(expand(choices)); }

// A 2-state is a three-digit key, one type per trio.
const Menu types[]={
    {{0,0,0}}, {{0,0,1}}, {{0,0,2}}, {{0,0,2},{0,1,1}},
    {{0,0,3}}, {{0,0,3},{0,1,2}}
};
int type(int n,int free){
    if(n<=1) return n;
    if(n==2) return free>=1?3:2;
    return free==2?5:4;
}
struct Step2 {
    int price=inf;  // least future allowance after x and y
    int options=-1;
};
Step2 step2[6][556][4][4];
int val2[6][556];
void init2(){
    weight[2].resize(556);
    Menu orders[6];
    for(int j=0;j<6;j++) orders[j]=expand(types[j]);
    int keys=0;
    for(int h=0;h<=5;h++) for(int k=0;k<=555;k++){
        Tri row=unpack(k);
        if(row!=sorted(row)||row[2]>5) continue;
        if(!h){
            keys++;
            for(int t:row) weight[2][k]+=sum(types[t][0]);
        }
        val2[h][k]=inf;
        for(int x=0;x<=3;x++) for(int y=0;y<=3;y++){
            Menu next;
            int price=inf;
            for(auto a:orders[row[0]]) for(auto b:orders[row[1]]) for(auto c:orders[row[2]]){
                Grid n{a,b,c},child{};
                int zero=0;
                bool ok=true;
                for(int i:digits) for(int u:digits) if(n[i][u]){
                    int A=beam(n,i,u,1),B=beam(n,i,u,2),D=beam(n,i,u,0);
                    if(A>x || B>y) ok=false;
                    int free=(A==0 && x==3)+(B==0 && y==3);
                    int count=n[i][u];
                    if(h) child[u][i]=type(count,free);
                    else {
                        zero=max(zero,D);
                        if(count==2 && !free){
                            if(D) ok=false;
                            zero=3;
                        }
                        if(count==3){
                            if(D || free<2) ok=false;
                            zero=3;
                        }
                    }
                }
                if(!ok) continue;
                if(!h) price=min(price,zero);
                else {
                    Tri v{};
                    int need=0;
                    for(int u:digits){
                        v[u]=pack(child[u]);
                        need=max(need,val2[h-1][v[u]]);
                    }
                    price=min(price,need);
                    if(need<inf) next.push_back(v);
                }
            }
            step2[h][k][x][y]={price,h?menu(2,next):-1};
            val2[h][k]=min(val2[h][k],x+y+price);
        }
    }
    require(keys==56);
    require(step2[0][4][3][3].price==3 && step2[0][4][2][3].price==inf);
    require(step2[0][11][0][0].price==1 && step2[0][11][1][0].price==0);
    cout<<"Nine-point keys: "<<keys<<" x 6 horizons x 16 capacity pairs\n";
}

// All ordered grids for 27, 81 and 243. R contains the state IDs and
// n contains the corresponding numbers of retained inputs.
template<class F> void grids(int m,int k,F visit){
    auto &pool=menus[m-1];
    Tri row=states[m][k];
    for(auto a:pool[row[0]]) for(auto b:pool[row[1]]) for(auto c:pool[row[2]]){
        Grid R{a,b,c},n{};
        for(int i:digits) for(int u:digits) n[i][u]=weight[m-1][R[i][u]];
        visit(R,n);
    }
}
Tri successors(int m,Grid child){
    Tri out{};
    for(int u:digits) out[u]=state(m,child[u]);
    return sorted(out);
}

// At size 27 use the minimum over grids of the maximum at occupied cells.
template<class F> void scan3(int h,int k,int x,int y,int L,F record){
    grids(3,k,[&](const Grid &R,const Grid &n){
        Grid child{};
        int need=0;
        for(int i:digits) for(int u:digits){
            if(!n[i][u]) { child[u][i]=zeroMenu[2]; continue; }
            int a=x-beam(n,i,u,1), b=y-beam(n,i,u,2), d=beam(n,i,u,0);
            if(a<0 || b<0) return;
            auto step=step2[h][R[i][u]][a/3][b/3];
            need=max(need,d+3*step.price);
            if(need>L) return;
            child[u][i]=step.options;
        }
        record(need,child);
    });
}
int price3(int h,int k,int x,int y){
    static map<array<int,4>,int> cache;
    auto [p,fresh]=cache.emplace(array<int,4>{h,k,x,y},inf);
    // 99 is an upper bound on the allowance even at h=5.
    if(fresh) scan3(h,k,x,y,99,[&](int n,Grid){p->second=min(p->second,n);});
    return p->second;
}
int advance3(int h,int k,int x,int y,int L){
    static map<array<int,5>,int> cache;
    auto [p,fresh]=cache.emplace(array<int,5>{h,k,x,y,L},-1);
    if(fresh){
        require(h>0);
        Menu next;
        scan3(h,k,x,y,L,[&](int,Grid child){next.push_back(successors(3,child));});
        require(!next.empty());
        p->second=menu(3,next);
    }
    return p->second;
}

// Return the successor menus of the input rows of a passing grid.
// The top level at width 243 stops at h=1, before its terminal grid.
template<class F> void scan4(int h,int k,int x,int y,int L,bool advance,F record){
    grids(4,k,[&](const Grid &R,const Grid &n){
        Grid child{};
        for(int i:digits) for(int u:digits) if(n[i][u]){
            int A=x-beam(n,i,u,1), B=y-beam(n,i,u,2), D=L-beam(n,i,u,0);
            if(A<0 || B<0 || D<0 || price3(h,R[i][u],A/3,B/3)>D/3) return;
        }
        if(advance) for(int i:digits) for(int u:digits){
            int A=x-beam(n,i,u,1), B=y-beam(n,i,u,2), D=L-beam(n,i,u,0);
            child[u][i]=n[i][u]?advance3(h,R[i][u],A/3,B/3,D/3):zeroMenu[3];
        }
        record(child);
    });
}
int advance4(int h,int k,int x,int y,int L){
    static map<array<int,5>,int> cache;
    auto [p,fresh]=cache.emplace(array<int,5>{h,k,x,y,L},-1);
    if(fresh){
        require(h>0);
        Menu next;
        scan4(h,k,x,y,L,h>1,[&](Grid child){
            // At h=1 only nonemptiness is inspected by the caller.
            if(h==1) next.push_back({zeroState[4],zeroState[4],zeroState[4]});
            else next.push_back(successors(4,child));
        });
        p->second=menu(4,next);
    }
    return p->second;
}
template<class F> void scan5(int h,int k,F record){
    grids(5,k,[&](const Grid &R,const Grid &n){
        Grid child{};
        for(int i:digits) for(int u:digits){
            if(!n[i][u]) {child[u][i]=zeroMenu[4];continue;}
            int A=81-beam(n,i,u,1), B=81-beam(n,i,u,2), D=81*(2*h+1)-beam(n,i,u,0);
            if(A<0 || B<0 || D<0) return;
            int id=advance4(h,R[i][u],A/3,B/3,D/3);
            if(menus[4][id].empty()) return;
            child[u][i]=id;
        }
        record(child);
    });
}
int initial(int m){
    int full=444;
    for(int t=2;t<m;t++){
        int z=zeroState[t];
        int e=zeroMenu[t]=menu(t,{{z,z,z}});
        zeroState[t+1]=state(t+1,{e,e,e});
        int f=menu(t,{{z,z,full}});
        full=state(t+1,{f,f,f});
    }
    return full;
}

// Audit the top-level states by level. Visit every child of every
// locally passing grid. Repeated states are evaluated only once.
struct Count{
    int states=0;
    long long grids=0,local=0,live=0;
    set<Tri> shapes;
};
map<pair<int,int>,Count> counts;
map<Tri,bool> visited;
bool test(int m,int h,int k){
    auto [p,fresh]=visited.emplace(Tri{m,h,k},false);
    if(!fresh) return p->second;
    int size=weight[m][k];
    auto &count=counts[{m-h,size}];
    count.states++;
    Tri row=states[m][k];
    long long num=1;
    for(int j:row) num*=menus[m-1][j].size();
    count.grids+=num;
    bool advance=m-h<4;
    auto accept=[&](Grid child){
        count.local++;
        bool ok=true;
        if(advance){
            Tri next=successors(m,child), sizes{};
            for(int u:digits){
                sizes[u]=weight[m][next[u]];
                if(sizes[u] && !test(m,h-1,next[u])) ok=false;
            }
            require(sum(sizes)==size);
            count.shapes.insert(sorted(sizes));
        }
        if(ok) {count.live++;p->second=true;}
    };
    if(m==4) scan4(h,k,27,27,27*(2*h+1),advance,accept);
    else scan5(h,k,accept);
    return p->second;
}
void exclude(int m){
    counts.clear();
    int k=initial(m);
    require(weight[m][k]==(m==4?81:243));
    cout<<"Width "<<weight[m][k]<<"\n";
    bool possible=test(m,m,k);
    cout<<"d  size  states  grids  local  live  splits\n";
    for(auto &[key,c]:counts){
        auto [d,s]=key;
        cout<<d<<"  "<<s<<"  "<<c.states<<"  "<<c.grids<<"  "<<c.local<<"  "<<c.live;
        for(auto t:c.shapes) cout<<"  ("<<t[0]<<","<<t[1]<<","<<t[2]<<")";
        cout<<"\n";
    }
    require(!possible);
    cout<<"Root excluded\n";
}
int main(){
    construction();
    init2();
    exclude(4);
    exclude(5);
}
