// Supplement to full81.cpp. Experimental only. Takes the fixed or exceptional
// second digit as a parameter. Checks a weaker terminal condition separately
// on each branch. The printed records must meet Fuse.obstruction.
// The completeness of this C++ search has not been verified by Lean.
#include <cstdio>
#include <array>
#include <vector>
#include <algorithm>
#include <unordered_map>
#include <string>
#include <ctime>
#include <unordered_set>
#include <cstring>
#include <memory>
#include <cstdint>
using namespace std;
struct Cell {
  unsigned char n=0,cost[5][3]{};
};
using State=vector<Cell>;
int pwr[]={1,3,9,27,81};
int countpt(const State&s){int r=0;for(auto &u:s)r+=u.n;return r;}
struct Split {
  State part[3];int cnt[3]{};
  Split(int width=0){for(auto &v:part)v.resize(width);}
  Split shift(int r)const{
    Split s;
    for(int u=0;u<3;u++){
      s.cnt[(u+r)%3]=cnt[u];
      s.part[(u+r)%3]=part[u];
    }
    return s;
  }
};
long long calls[4][8]{},nodes[4][8]{},wins[4][8]{},op=0;
long long limit=5000000;
unordered_map<string,bool> tab[4][8];
void stats(){
  for(int j=0;j<4;j++)for(int t=0;t<8;t++)if(calls[j][t]||nodes[j][t])
    printf("%d/%d calls %lld cache %llu combinations %lld survive %lld\n",j,t,calls[j][t],
     (unsigned long long)tab[j][t].size(),nodes[j][t],wins[j][t]);
}
bool solve(int j,int t,const State& S);
bool last(int t,const Cell& c){
 if(c.n<2)return true;
 int slots=(!c.cost[4][0]);
 for(int d=4;d>=max(0,t-3);d--){
    int k=(!c.cost[d][1])+(!c.cost[d][2]);
    if(k==2&&slots)return true;
    if(k)slots++;
 }
 return c.n==2&&slots;
}
bool viable(int j,int t,const State& S) {
    // At a fixed input, unassigned neighbours at input order h
    // cost blocks of 3^h in bins d >= max(0,t-h), including the
    // terminal horizontal bin (4,0). Larger blocks have fewer bins
    // to choose from when capacities are rounded to multiples.
    int n=int(S.size()),total=0,sums[10]{};
    for(int x=0;x<n;x++){total+=S[x].n;sums[x/3]+=S[x].n;}
    for(int x=0;x<n;x++) if(S[x].n){
        auto &c=S[x];
        int prev=c.n, available[5]{};
        if(prev>=2&&!last(t,c))return false;
        int need[4]{};need[3]=prev-1;
        if(j<=2){need[2]=sums[x/3]-prev;prev+=need[2];}
        if(j<=1){
           int start=x/9*3;
           need[1]=sums[start]+sums[start+1]+sums[start+2]-prev;
           prev+=need[1];
        }
        if(j<=0)need[0]=total-prev;
        // Recompute total capacity available in units of each block size,
        // subtracting assignments made at earlier (larger) block sizes.
        for(int h=3; h>=j; h--)if(need[h]){
           int amount=need[h], scale=pwr[h];
           for(int d=max(0,t-h);d<=4&&amount;d++){
              int m=27- c.cost[d][1],q=27- c.cost[d][2];
              int free=m/scale+q/scale-available[d]/scale;
              if(d==4)free+=(27-c.cost[4][0])/scale;
              int use=min(amount,free);
              amount-=use;
              available[d]+=scale*use;
           }
           if(amount)return false;
        }
    }
    return true;
}
bool fast(int j,int t,const State&S){
  int step=S.size()/3;
  for(int i=0;i<3;i++){
    auto N=countpt(State(S.begin()+step*i,S.begin()+step*(i+1)));
    if(N>=2&&!solve(j+1,t,State(S.begin()+step*i,S.begin()+step*(i+1))))return false;
  }
  return true;
}
using Options=vector<Split>;
using Ptr=shared_ptr<Options>;
unordered_map<string,Ptr> childtab[4][8][2];
long stored=0;
long cachehits[4][8]{};

string keyAt(int j,int t,const State& S, bool frontier=false){
  string key;key.reserve(S.size()*13);
  for(auto &c:S){
    key+=char(c.n);
    if(c.n)for(int d=max(0,t-3);d<=4;d++)for(int r=(d==4?0:1);r<=2;r++){
      int f=frontier&&d>t-j?1:pwr[max(j,t-d)];
      key+=char((c.cost[d][r]+f-1)/f);
    }
  }
  return key;
}
string fold(const State&S,int pos,int len,int t){
  if(len==1){
    auto &c=S[pos]; string v(1,char(c.n));
    if(c.n)for(int d=max(0,t-3);d<=4;d++)for(int r=d==4?0:1;r<=2;r++)v+=char(c.cost[d][r]);
    return v;
  }
  int st=len/3;
  string a=fold(S,pos,st,t), b=fold(S,pos+st,st,t), c=fold(S,pos+2*st,st,t);
  return min(a+b+c,min(b+c+a,c+a+b));
}
Ptr getChoices(int j,int t,const State& S,bool first);
int slope(int i,int h,int u,int v){return ((h-i)*(v-u)+6)%3;}
void shifts(Options &ans,Split &&z,bool first) {
  if(!first){ans.push_back(z.shift(1));ans.push_back(z.shift(2));}
  ans.push_back(move(z));
}

using Pop=array<unsigned char,3>;
struct Slot {
   State s;
   unordered_map<int,bool> memo;
   bool allow(int x,int y,int z){
     if(!x&&!y&&!z)return true;
     if(x>27||y>27||z>27)return false;
     x=(x+2)/3;y=(y+2)/3;z=(z+2)/3;
     int k=100*x+10*y+z;
     if(auto it=memo.find(k);it!=memo.end())return it->second;
     State a=s;
     for(auto& c:a)if(c.n){
       c.cost[4][0]+=3*x;
       c.cost[4][1]+=3*y;
       c.cost[4][2]+=3*z;
     }
     return memo[k]=solve(1,5,a);
   }
};
struct Form {
   Pop cnt;
   array<Slot*,3> part;
   bool ok(const Pop& B,const Pop& C)const{
     for(int u=0;u<3;u++)if(auto v=part[u]){
        int a=(u+1)%3,b=(u+2)%3;
        if(!v->allow(B[u]+C[u],B[a]+C[b],B[b]+C[a]))return false;
     }
     return true;
   }
};
unordered_map<string,Slot> slots;
struct Profiles {vector<Form> all;};
unordered_map<string,Profiles> prof;
Profiles& build4(const State& child){
   auto [it,add]=prof.try_emplace(keyAt(1,4,child));
   Profiles &obj=it->second;
   if(!add)return obj;
   auto ptr=getChoices(1,4,child,true);
   for(auto &row:*ptr){
      Form f{};
      for(int u=0;u<3;u++)if((f.cnt[u]=row.cnt[u])){
         auto &S=row.part[u];
         auto [ptr2,ad]=slots.try_emplace(keyAt(1,5,S,true));
         if(ad)ptr2->second.s=S;
         f.part[u]=&ptr2->second;
      }
      obj.all.push_back(f);
   }
   return obj;
}
Form shift(const Form& f,int d){
   Form z;
   for(int i=0;i<3;i++){
      z.cnt[i]=f.cnt[(i+d)%3];
      z.part[i]=f.part[(i+d)%3];
   }
   return z;
}
long long combos=0;
int filtered=0;
bool withException=false;
unordered_map<string,bool> hitX;
bool feasible4(const State& v,int w){
  auto& items=build4(v).all;
  for(auto &it:items){
    bool ok=true;
    for(int u=0;u<3;u++)if(auto R=it.part[u]){
       bool pass=false;
       for(int a=0;a<=9&&!pass;a++)for(int b=0;b<=9&&!pass;b++){
         int g=(w+2)/3-a-b;
         if(0<=g&&g<=9&&R->allow(3*g,3*a,3*b))pass=true;
       }
       if(!pass){ok=false;break;}
    }
    if(ok)return true;
  }
  return false;
}
bool local4(const State& V,int w){
  if(w>81)return false;
  auto k=keyAt(1,4,V)+char((w+2)/3);
  auto i=hitX.find(k);if(i!=hitX.end())return i->second;
  return hitX[k]=feasible4(V,w);
}
int survivors=0;
bool quick4(const State& S) {
   int total=countpt(S);
   for(int i=0;i<3;i++){
     State V(S.begin()+9*i,S.begin()+9*i+9);
     int m=countpt(V);if(!m)continue;
     if(!local4(V,total-m))return false;
   }
   survivors++;
   return true;
}
Options choices(int j,int t,const State& S,bool first=false,bool any=false){
  Options ans;
  int N=countpt(S),len=(int)S.size(),d=t-j;
  if(!N){ans.emplace_back(len);return ans;}
  if(N==1||d<0){
    Split z(len);z.part[0]=S;z.cnt[0]=N;
    if(N==1||solve(j,t+1,S))shifts(ans,move(z),first);
    return ans;
  }
  if(j==3){
    auto &v=S[0];
    int free=(!v.cost[d][1])+(!v.cost[d][2]);
    // The last three inputs can have a common label or a 2+1 split.
    // Once a singleton is removed the two others may have either orientation.
    if((d<4&&(d>0||v.cost[0][1]||v.cost[0][2])&&solve(j,t+1,S))||(d==4&&N==2&&!v.cost[d][0])){
      Split z(1);z.part[0]=S;z.cnt[0]=N;shifts(ans,move(z),first);
      if(any)return ans;
    }
    if(free>=N-1 && (d<4 || N==2 || !v.cost[d][0])){
      for(int u:{1,2}){
        Split z(1);
        z.cnt[0]=N-1;z.cnt[u]=1;
        z.part[u][0]=z.part[0][0]=v;
        z.part[u][0].n=1;z.part[0][0].n=N-1;
        if(d==4||solve(3,t+1,z.part[0]))shifts(ans,move(z),first);
        if(any&&!ans.empty())return ans;
      }
    }
    return ans;
  }
  int step=len/3,scale=pwr[j];
  Ptr con[3];
  bool reduce=first;
  for(int i=0;i<3;i++){
    State v(S.begin()+step*i,S.begin()+step*(i+1));
    con[i]=getChoices(j+1,t,v,reduce);
    if(con[i]->empty())return ans;
    if(countpt(v))reduce=false;
  }
  if(j==0&&N>=66) {
    printf("top t=%d N=%d options=%llu,%llu,%llu before=%lld target %.0f\n",t,N,
       (unsigned long long)con[0]->size(),(unsigned long long)con[1]->size(),(unsigned long long)con[2]->size(),
       op,double(con[0]->size())*con[1]->size()*con[2]->size());
  }
  if(j==0&&t==3&&N>=50&&any&&con[0]->size()>1&&con[1]->size()>1&&con[2]->size()>1) {
    // All incoming costs are the same within one input row / output colour.
    // Group by the three population counts, test the colours independently,
    // and only join surviving choices. Inside each row all new costs are
    // multiples of three, so a charge of 3a-2, 3a-1, or 3a is equivalent.
    struct Row {
       const Split* rep;
       signed char seen[3][100]{};
       bool allow(int u,int idx){
         if(!idx||!rep->cnt[u])return true;
         auto &v=seen[u][idx];
         if(v)return v==1;
         auto a=rep->part[u];
         for(auto &c:a)if(c.n){
           c.cost[3][1]+=idx/10*3;
           c.cost[3][2]+=idx%10*3;
         }
         bool good=solve(1,4,a);
         v=good?1:-1;
         return good;
       }
    };
    struct Group {
      array<int,3> cnt;
      vector<Row> rows;
      unordered_map<int,vector<const Split*>> cache;
      const vector<const Split*>* good(const Group& left,const Group& right) {
         int val[3]{},code=0;
         for(int u=0;u<3;u++)if(cnt[u]) {
           int one=left.cnt[(u+1)%3]+right.cnt[(u+2)%3];
           int two=left.cnt[(u+2)%3]+right.cnt[(u+1)%3];
           if(one>27||two>27)return nullptr;
           val[u]=10*((one+2)/3)+(two+2)/3;
           code=100*code+val[u];
         }
         auto it=cache.find(code);
         if(it!=cache.end())return it->second.empty()?nullptr:&it->second;
         auto &v=cache[code];
         for(auto &r:rows)if(r.allow(0,val[0])&&r.allow(1,val[1])&&r.allow(2,val[2]))v.push_back(r.rep);
         return v.empty()?nullptr:&v;
      }
    };
    vector<Group> G[3];
    for(int i=0;i<3;i++){
       unordered_map<int,int> index;
       for(auto &r:*con[i]){
          int k=r.cnt[0]*32+r.cnt[1];
          if(index.count(k)==0){
             index.emplace(k,(int)G[i].size());
             G[i].emplace_back();
             G[i].back().cnt={r.cnt[0],r.cnt[1],r.cnt[2]};
          }
          G[i][index[k]].rows.push_back(Row{&r,{}});
       }
    }
    printf("groups N=%d %llu x %llu x %llu op %lld\n",N,(unsigned long long)G[0].size(),(unsigned long long)G[1].size(),(unsigned long long)G[2].size(),op);
    long long total=0,passed=0,attempt=0;
    for(auto &A:G[0])for(auto &B:G[1])for(auto &C:G[2]) {
       total++;
       auto ga=A.good(B,C);if(!ga)continue;
       auto gb=B.good(C,A);if(!gb)continue;
       auto gc=C.good(A,B);if(!gc)continue;
       passed++;
       Group *grp[]={&A,&B,&C};
       int q[3]{},extra[3][3][3]{};
       for(int u=0;u<3;u++)for(int i=0;i<3;i++){
          q[u]+=grp[i]->cnt[u];
          for(int h=0;h<3;h++)if(h!=i)for(int v=0;v<3;v++)if(u!=v)
              extra[u][i][slope(i,h,u,v)]+=grp[h]->cnt[v];
       }
       int order[]={0,1,2};
       sort(order,order+3,[&](int a,int b){return q[a]>q[b];});
       for(auto a:*ga)for(auto b:*gb)for(auto c:*gc){
          attempt++;
          if(attempt%100000==0)printf("slots %llu profiles %llu combos %lld\n",slots.size(),prof.size(),combos); if(attempt%100000==0)printf("progress N=%d groups %lld passed %lld trials %lld op %lld\n",N,total,passed,attempt,op);
          const Split* parts[]={a,b,c};
          bool ok=true;
          for(int u:order)if(q[u]>1){
            State sub(27);
            for(int i=0;i<3;i++)for(int h=0;h<9;h++){
                auto &e=sub[9*i+h];e=parts[i]->part[u][h];
                if(e.n)for(int r:{1,2})e.cost[3][r]+=extra[u][i][r];
            }
            if(!solve(0,4,sub)){ok=false;break;}
          }
          if(ok){
            // Pairs with one common fourth-digit value in every last triple.
            // A legal extension in the exception case would also need to pass
            // the independent theorem Torus.Pencil.Fuse.obstruction.
            bool barred=false;
            if(withException&&N==72){
              for(int m=0;m<3;m++)for(int x=1;x<3;x++)for(int y=1;y<3;y++){
                int u=(m+x)%3,v=(m+y)%3;
                bool first=true,second=true;
                for(int h=0;h<9;h++){
                  first&=a->part[m][h].n==2&&a->part[u][h].n==1;
                  second&=b->part[m][h].n==2&&b->part[v][h].n==1;
                }
                auto works=[&](int direction){
                  return c->cnt[(m+3-direction)%3]>0 &&
                    (c->cnt[m]>9 || c->cnt[(m+direction)%3]>0);
                };
                if(first&&second&&c->cnt[m]>=9&&works(x)&&works(y))barred=true;
              }
            }
            if(!barred){puts("UNRESOLVED terminal record");exit(5);}
            filtered++;
            printf("barred N=%d %lld %lld %lld\n",N,total,passed,attempt);
            for(auto part:parts){
              for(int i=0;i<9;i++)printf(" (%d%d%d)",part->part[0][i].n,part->part[1][i].n,part->part[2][i].n);
              puts("");
            }
            continue;
          }
       }
    }
    printf("finished N=%d groups %lld passed %lld trials %lld op %lld\n",N,total,passed,attempt,op);
    return ans;
  }
  for(const auto&A:*con[0])for(const auto&B:*con[1])for(const auto&C:*con[2]){
    if(j==0&&t==2&&N==72&&C.cnt[0]!=18&&C.cnt[1]!=18&&C.cnt[2]!=18)continue;
    if(++op%10000000==0)printf("progress %lld time %.1f stored %ld\n",op,double(clock())/CLOCKS_PER_SEC,stored);
    if(op>=limit){printf("search limit reached after %.2f sec\n",double(clock())/CLOCKS_PER_SEC);stats();exit(3);}
    nodes[j][t]++;
    if(j==0&&N>=66&&nodes[j][t]%100000==0)printf("frontier %d N%d %lld %d,%d,%d %d,%d,%d %d,%d,%d\n",t,N,nodes[j][t],A.cnt[0],A.cnt[1],A.cnt[2],B.cnt[0],B.cnt[1],B.cnt[2],C.cnt[0],C.cnt[1],C.cnt[2]);
    const Split* part[]={&A,&B,&C};
    Split z(len); bool ok=true;
    for(int u=0;u<3&&ok;u++)for(int i=0;i<3&&ok;i++)if(part[i]->cnt[u]){
      z.cnt[u]+=part[i]->cnt[u];
      int add[3]{};
      for(int h=0;h<3;h++)if(h!=i)for(int v=0;v<3;v++)if(u!=v||d==4)
        add[slope(i,h,u,v)]+=scale*part[h]->cnt[v];
      for(int b=0;b<step&&ok;b++){
        Cell &q=z.part[u][i*step+b];q=part[i]->part[u][b];
        if(q.n)for(int r=0;r<3;r++)if((q.cost[d][r]+=add[r])>27){ok=false;break;}
      }
    }
    if(!ok)continue;
    int order[]={0,1,2};
    sort(order,order+3,[&](int a,int b){return z.cnt[a]<z.cnt[b];});
    for(int u:order)if(z.cnt[u]>1&&!solve(j,t+1,z.part[u])){ok=false;break;}
    if(!ok)continue;
    wins[j][t]++;
    ans.push_back(move(z));
    if(any){
      if(j==0&&t<2){
        printf("win j%d t%d N%d ",j,t,N);
        for(int i=0;i<3;i++){printf(" ");for(int k=0;k<step;k++) {
          printf("(");for(int u=0;u<3;u++)printf("%d",part[i]->part[u][k].n);printf(")");
        }}
        puts("");
      }
      return ans;
    }
  }
  return ans;
}
bool neededPairs(int j,int t,const State& S) {
  if(j>0||t!=2)return true;
  int active[3]{},step=(int)S.size()/3;
  for(int i=0;i<3;i++) {
    State child(S.begin()+step*i,S.begin()+step*(i+1));
    active[i]=countpt(child);
    if(active[i]>1&&!solve(j+1,t,child))return false;
  }
  if(active[0]*active[1]*active[2]==0||t>=4)return true;
  int cols[]={0,1,2};
  sort(cols,cols+3,[&](int a,int b){return active[a]<active[b];});
  for(int i:cols) {
     State z(S.size());
     copy_n(S.begin()+step*((i+1)%3),step,z.begin());
     copy_n(S.begin()+step*((i+2)%3),step,z.begin()+step);
     if(!solve(j,t,z))return false;
  }
  return true;
}
bool enough(int t,const int* c){
 switch(t){
  case 0:return (true);
  case 1:return (true);
  case 2:return (c[2]>=3);
  case 3:return (true);
  case 4:return (c[0]>=3&&c[1]>=3&&c[2]>=3);
  case 5:return (c[2]>=3);
  case 11:return (c[2]>=1);
  case 12:return (c[1]>=2&&c[2]>=3);
  case 13:return (c[1]>=1&&c[2]>=1);
  case 15:return (c[1]>=2&&c[2]>=3);
  case 22:return (c[1]>=2&&c[2]>=3);
  case 23:return (c[0]>=2&&c[1]>=2&&c[2]>=3);
  case 25:return (c[0]>=2&&c[1]>=2&&c[2]>=3);
  case 33:return (c[0]>=1&&c[1]>=1&&c[2]>=1);
  case 35:return (c[0]>=2&&c[1]>=2&&c[2]>=3);
  case 55:return (c[0]>=2&&c[1]>=2&&c[2]>=3);
  case 111:return (c[2]>=2)||(c[0]>=1&&c[1]>=1&&c[2]>=1);
  case 112:return (c[1]>=3&&c[2]>=3)||(c[0]>=2&&c[1]>=2&&c[2]>=3);
  case 113:return (c[0]>=1&&c[1]>=1&&c[2]>=1);
  case 115:return (c[0]>=1&&c[1]>=3&&c[2]>=3)||(c[0]>=2&&c[1]>=2&&c[2]>=3);
  case 122:return (c[0]>=2&&c[1]>=3&&c[2]>=3);
  case 123:return (c[0]>=2&&c[1]>=3&&c[2]>=3);
  case 125:return (c[0]>=2&&c[1]>=3&&c[2]>=3);
  case 133:return (c[0]>=1&&c[1]>=1&&c[2]>=2);
  case 135:return (c[0]>=2&&c[1]>=3&&c[2]>=3);
  case 155:return (c[0]>=2&&c[1]>=3&&c[2]>=3);
  case 222:return (c[0]>=3&&c[1]>=3&&c[2]>=3);
  case 233:return (c[0]>=3&&c[1]>=3&&c[2]>=3);
  case 333:return (c[0]>=1&&c[1]>=1&&c[2]>=2);
  case 335:return (c[0]>=3&&c[1]>=3&&c[2]>=3);
  default:return false;
 }
}
long long lows=0;
bool tableEnd(const State& S){
    lows++;
    if(S.size()!=3)abort();
    int c[3]{-1,-1,-1},kind[3]{},potential[3]{};
    for(int h=0;h<3;h++){
      auto& z=S[h];
      if(!z.n)continue;
      for(int r:{0,1,2}){
        if(z.cost[4][r]>27)return false;
        int b=(27-z.cost[4][r])/9;
        if(c[r]<0)c[r]=b;
        else if(c[r]!=b)abort();
      }
      int f=(!z.cost[3][1])+(!z.cost[3][2]);
      kind[h]=z.n==3?4:z.n;
      if(f>=z.n-1&&z.n>=2)potential[h]=1;
    }
    sort(c,c+3);
    for(int i=0;i<=potential[0];i++)for(int j=0;j<=potential[1];j++)for(int k=0;k<=potential[2];k++){
      int t[3]{kind[0]+i,kind[1]+j,kind[2]+k};
      sort(t,t+3);
      if(enough(100*t[0]+10*t[1]+t[2],c))return true;
    }
    return false;
}
bool solve(int j,int t,const State&S){
  if(j==2&&t==6&&countpt(S)>0)return tableEnd(S);
  if(countpt(S)<2)return true;
  if(j<3){
    int step=S.size()/3,branch=-1;
    for(int k=0;k<3;k++)for(int x=0;x<step;x++)if(S[k*step+x].n){
      if(branch==-1)branch=k;
      else if(k!=branch)branch=-2;
    }
    if(branch>=0)return solve(j+1,t,State(S.begin()+branch*step,S.begin()+branch*step+step));
  }
  if(t>j+4){
    if(j==3)return true;
    int step=S.size()/3;
    for(int i=0;i<3;i++)
      if(!solve(j+1,t,State(S.begin()+step*i,S.begin()+step*(i+1))))return false;
    return true;
  }
  calls[j][t]++;
  if(j==3)return last(t,S[0]);
  string key=keyAt(j,t,S);
  auto &T=tab[j][t];
  auto h=T.find(key);if(h!=T.end())return h->second;
  bool v=(j>0||viable(j,t,S))&&neededPairs(j,t,S)&&(j==0&&t==4?quick4(S):!choices(j,t,S,true,true).empty());
  if(T.size()<1200000)T.emplace(move(key),v);
  return v;
}
Ptr getChoices(int j,int t,const State& S,bool first){
  auto& C=childtab[j][t][first];
  string key=keyAt(j,t,S,true);
  auto it=C.find(key);
  if(it!=C.end()){cachehits[j][t]++;return it->second;}
  Ptr result=make_shared<Options>(choices(j,t,S,first));
  auto &v=*result;
  if(j<3&&v.size()>1){
    unordered_set<string> seen;
    size_t i=0;
    for(size_t h=0;h<v.size();h++){
       string w;
       for(int u=0;u<3;u++){
         w+=char(v[h].cnt[u]);
         if(v[h].cnt[u])w+=fold(v[h].part[u],0,int(S.size()),t+1);
       }
       if(seen.insert(move(w)).second){ if(h!=i)v[i]=move(v[h]);i++; }
    }
    v.resize(i);
    v.shrink_to_fit();
    if(j==1)sort(v.begin(),v.end(),[](const Split& a,const Split& b){
       auto score=[](const Split& o){int x=0;for(int u:o.cnt)x+=u*u;return x;};
       return score(a)<score(b);
    });
  }
  if(stored<1800000&&C.size()<160000){C.emplace(move(key),result);stored+=1+v.size();}
  return result;
}

int main(int argc,char **argv){
  setvbuf(stdout,nullptr,_IONBF,0);
  limit=1200000000;
  bool active=argc>1&&atoi(argv[1]);
  withException=active;
  State S(27);
  for(int i=0;i<3;i++)for(int t=0;t<9;t++){
     Cell& c=S[i*9+t];c.n=3;
     if(active&&i==2&&t>=6)c.n=0;
     if(active&&i==2&&t<6)c.cost[0][slope(t/3,2,0,1)]=27;
     if(active&&i!=2)c.cost[1][slope(i,2,0,1)]=9;
  }
  bool ok=solve(0,2,S);
  printf("test %d survived %d after %.2f sec local tests %llu passgroups %d\n",active,ok,double(clock())/CLOCKS_PER_SEC,hitX.size(),survivors);
  printf("evaluated %lld tables\n",lows);
  stats();
  printf("exception %d forbidden records %d unresolved %d\n",withException,filtered,int(ok));
  return ok ? 4 : 0;
}
