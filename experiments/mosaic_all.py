from arcsix import *
import itertools as it
def patterns():
 S=set()
 for a in it.product(range(4),repeat=9):
  if sum(a)!=6:continue
  r=[sum(a[3*i:3*i+3]) for i in range(3)]
  c=[sum(a[i::3]) for i in range(3)]
  if max(r+c)>3:continue
  s=[i+j for i,j in zip(r,c)]
  if s!=sorted(s,reverse=True):continue
  S.add(min(tuple(a[3*i+j if not f else 3*j+i] for i in p for j in p) for f in [0,1] for p in it.permutations(range(3)) if [s[i] for i in p]==s))
 return sorted(S, key=lambda a:(-sum(a[::4]),a))
def model(p):
 m=[(i,j) for i in range(3) for j in range(3) for _ in range(p[i*3+j])]
 # ensure label zero starts in group 0, on side 0
 if m[0][0]!=0: m=sorted((j,i) for i,j in m)
 s=CNF(6,3,2)
 D=s.ch;cl=s.clause
 def bit(i):return D[2,i,0][1]
 def eq(i,j):return s.eq[3,i,j,2] if i!=j else 1
 for l,(f,g) in enumerate(m):
  i=l*6
  for u in range(3):
   cl(D[3,i+u,0][f]);cl(D[3,i+u+3,0][g]);cl(s.eq[2,i+u,i+u+3,1])
   if f!=g and u>0:cl(s.eq[2,i,i+u,1])
   for j in range(0,i,6):
    for x in (0,3):
     cl(-s.W(i+x+u,j+x+u));cl(-s.E(i+x+u,j+x+u))
     cl(-s.E(i+x+u,j+3-x+u),s.eq[2,i+u,j+u,1])
  for x in (0,3):
   for j in range(0,i,6):
    if m[l][x//3]!=m[j//6][x//3]:continue
    for u in (1,2):
     cl(eq(i+x,i+x+u),eq(i+x,j+x+u))
     cl(eq(j+x,i+x+u),eq(j+x,j+x+u))
 # only fix ternary digit permutations independently, plus binary last
 for d in (1,2):
  for i in s.ids:
   for c in (1,2):
    cl(-D[3,i,d][c],*(s.ands(s.eq[3,i,j,d],D[3,j,d][c-1]) for j in range(i)))
 for d in (1,2):
  for i in s.ids:
   cl(-D[2,i,d][1],*(s.eq[2,i,j,d] for j in range(i)))
 return s
def task(p):
 name='mx'+''.join(map(str,p))
 model(p).solve(name,40)
 (path/('puzzle'+name+'.cnf')).unlink(missing_ok=True)
if __name__=='__main__':
 import multiprocessing as mp
 S=patterns()
 print(len(S),flush=True)
 with mp.Pool(4) as pool:pool.map(task,S,chunksize=1)
