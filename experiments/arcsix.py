from itertools import combinations as pairs,product
from pathlib import Path
import subprocess as sp
import shutil
import tempfile
scratch = tempfile.TemporaryDirectory(prefix="torus-board-")
path = Path(scratch.name)
exe = shutil.which("cadical")
if not exe:
 raise SystemExit("Install CaDiCaL and add its directory to PATH for this optional experiment.")
class CNF:
 def var(s):
  s.k+=1
  return s.k
 def clause(s,*l):s.cs.append(list(l))
 def ands(s,*l):
  if not l:return 1
  if len(l)==1:return l[0]
  t=s.var()
  for x in l:s.clause(-t,x)
  s.clause(t,*[-x for x in l])
  return t
 def ors(s,*l):return -s.ands(*[-x for x in l])
 def __init__(s,N,a,b):
  s.k=0;s.cs=[];s.clause(s.var())
  s.n=N;s.a=a;s.b=b
  s.ids=range(N*6)
  s.ch={};s.eq={};s.lit={}
  for p,t in [(2,a),(3,b+1)]:
   for i in s.ids:
    for d in range(t):
     dig=[s.var() for _ in range(p)]
     s.ch[p,i,d]=dig
     s.clause(*dig)
     for x,y in pairs(dig,2):s.clause(-x,-y)
     if i==0:s.clause(dig[0])
   for i,j in pairs(s.ids,2):
    e=1
    for d in range(t):
     eq=s.var()
     for x,y in zip(s.ch[p,i,d],s.ch[p,j,d]):s.clause(-x,-y,eq);s.clause(-eq,-x,y)
     e=s.ands(eq,e)
     s.eq[p,i,j,d+1]=s.eq[p,j,i,d+1]=e
   for tr in pairs(s.ids,3):
    i,j,k=tr
    if len({x//6 for x in tr})==3:continue
    def column(i):return (i//3)%2 if p==2 else i%3
    if column(i)==column(k): k,j=j,k
    if column(j)==column(k): k,i=i,k
    terms=[]
    if column(i)==column(j):
     if column(j)==column(k): flag=1
     else:
      for d in range(1,t+1):terms.append(s.ands(s.eq[p,i,j,d],-s.eq[p,i,k,d]))
      terms.append(s.eq[p,i,j,t])
      flag=s.ors(*terms)
    else:
     pre=1
     for d in range(1,t+1):
      terms.append(s.ands(pre,-s.eq[p,i,j,d],-s.eq[p,i,k,d],-s.eq[p,j,k,d]))
      pre=s.ands(s.eq[p,i,j,d],s.eq[p,i,k,d])
     terms.append(pre);flag=s.ors(*terms)
    s.lit[p,tr]=flag
  for tr in pairs(s.ids,3):
   if len({x//6 for x in tr})<3:s.clause(-s.lit[2,tr],-s.lit[3,tr])
 def W(s,i,j):return s.eq[2,i,j,s.a] if i!=j else 1
 def E(s,i,j):return s.eq[3,i,j,s.b] if i!=j else 1
 def same(s,p,*l):
  fn=s.W if p==2 else s.E
  for x in l[1:]:s.clause(fn(l[0],x))
 def solve(s,tag,tm=20):
  fn=path/('puzzle'+tag+'.cnf')
  fn.write_text(f'p cnf {s.k} {len(s.cs)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in s.cs))
  try:r=sp.run([exe,'-q',fn],capture_output=True,timeout=tm,text=True)
  except sp.TimeoutExpired: print(tag,'timeout');return
  if r.returncode==20:print(tag,'no');return
  if r.returncode!=10:print(tag,r.stdout[:170],r.stderr[:100]);return
  y=set(int(v) for row in r.stdout.splitlines() if row.startswith('v ') for v in row.split()[1:])
  def pt(i,p,n):
   return ''.join(str(h) for d in range(n) for h,k in enumerate(s.ch[p,i,d]) if k in y)
  print(tag,[[pt(i,2,s.a)+'/'+pt(i,3,s.b+1) for i in range(3*j,3*j+3)] for j in range(2*s.n)])
if __name__=='__main__':
 for t in range(8):
  s=CNF(2 if t<4 else 3,3,2)
  s.same(3,0,9)
  if t==0:s.same(2,0,1,2)
  if t==1:s.same(2,3,4,5)
  if t==2:s.same(2,0,7)
  if t==3:s.same(2,1,8)
  if t==4:s.same(2,0,13)
  if t==5:s.same(2,1,14)
  if t==6:s.same(2,3,16)
  if t==7:s.same(2,4,17)
  s.solve('x'+str(t),4)
