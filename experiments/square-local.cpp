// Local search for small torus caps. Usage: n goal seed iterations uniqueColumns
#include <algorithm>
#include <array>
#include <vector>
#include <iostream>
#include <random>
#include <climits>
using namespace std;
int main(int argc,char **v) {
 if (argc!=6) return 1;
 int n=atoi(v[1]), k=atoi(v[2]), s=atoi(v[3]), it=atoi(v[4]), uniq=atoi(v[5]);
 mt19937 gen(s);
 int N=n*n, D=n+n/3;
 vector<vector<int>> inc(N),rows(n*D);
 for(int i=0;i<N;i++)for(int t=0;t<D;t++){
  int x=i%n, y=i/n,l=t*n+(t<n?(y+t*x)%n:(x+3*t*y)%n);
  inc[i].push_back(l);rows[l].push_back(i);
 }
 vector<int> cnt(n*D),bad(N),col(n),G(k,-1),tab(N);
 auto add=[&](int i,int d){
  if(i<0)return;
  col[i%n]+=d;
  for(int l:inc[i]){int r=cnt[l];cnt[l]+=d;if(r==(d==1?1:2))for(int j:rows[l])bad[j]+=d;}
 };
 int best=INT_MAX,wait=0;
 for(int u=0;u<it;u++) {
  if(u==0||wait>3000){
   for(int i:G)add(i,-1); wait=0;
   for(int &i:G){int z=0,m=INT_MAX;
    for(int j=0;j<N;j++)if(!(uniq&&col[j%n])&&bad[j]<=m){
     if(bad[j]<m)m=bad[j],z=0;
     if(gen()%++z==0)i=j;
    }
    add(i,1);
   }
  }
  int e=0,nv=0;array<int,200> a;
  for(int i:G)for(int l:inc[i])if(cnt[l]>2){a[nv++]=l;break;}
  if(nv==0){
   cout<<"found "<<u<<endl;for(int i:G)cout<<i%n<<","<<i/n<<" "; cout<<endl;return 0;
  }
  int l=a[gen()%nv]; int m=INT_MAX,z=0,bx=-1,by=-1;
  for(int h=0;h<k;h++){
   int i=G[h]; if(inc[i][l/n]!=l)continue;
   add(i,-1); int rem=0;
   for(int ll:inc[i])rem+=(cnt[ll]>=2);
   for(int j=0;j<N;j++)if(!(uniq&&col[j%n])&&bad[j]-rem<=m&&i!=j&&tab[j]<=u){
    if(bad[j]-rem<m)m=bad[j]-rem,z=0;
    if(gen()%++z==0)bx=h,by=j;
   }
   add(i,1);
  }
  if(bx<0){wait=4000;continue;}
  int i=G[bx];add(i,-1);add(by,1);tab[i]=u+4+gen()%7;G[bx]=by;
  wait++;
  if(nv<best){best=nv;cerr<<u<<" involved "<<nv<<endl;wait=0;}
 }
}
