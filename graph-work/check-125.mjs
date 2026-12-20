// Necessary-condition checks used in the proposed exclusion at width 125.
// Run with node graph-work/check-125.mjs. No imports beyond the Node standard library.
// The arguments connecting these finite tests are in derivations/width-125.md.
// This script is an experiment, not a Lean certificate.
import assert from "node:assert/strict";

const F=[0,1,2,3,4], nonzero=F.slice(1);
const total=a=>a.reduce((x,y)=>x+y,0);
const mod=x=>(x%5+5)%5;
const bits=n=>n.toString(2).split("1").length-1;
const directions=(x,y)=>(y*mod(x)**3%5+5)%5;
const sorted=a=>[...a].sort((a,b)=>a-b);
const count=a=>F.map(h=>a.filter(t=>t===h).length);
const fromNumber=n=>F.map(i=>Math.floor(n/5**i)%5);
const pairs=(a,act)=>{for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)act(a[i],a[j])};

// One digit. Compute the possible multiplicity patterns, including the
// placement of the three colors in a row of type 221.
function digitTest(){
 let patterns=new Set(), affine=0;
 for(let u=0;u<3125;u++){
  let a=fromNumber(u), v=count(a), profile=sorted(v).reverse().join("");
  let lines=F.map(s=>count(a.map((y,i)=>mod(y-s*i))));
  let missing=F.filter(s=>Math.max(...lines[s])===1);
  if(missing.length>=2){
   assert(lines.some(l=>Math.max(...l)===5));
   affine++;
  }
  if(lines.slice(1).some(l=>Math.max(...l)>=3))continue;
  patterns.add(v.join(""));
  if(profile==="50000")continue;
  assert(missing.every(s=>s===0));
  assert(["41000","32000","22100"].includes(profile));
  if(profile==="22100"){
    const t=a.indexOf(v.indexOf(1));
    for(let i of F)assert.equal(a[i],a[mod(2*t-i)]);
    const [y,z]=F.filter(h=>v[h]===2);
    assert.equal(mod(y+z-2*a[t]),0);
  }
  if(Math.max(...v)<=2)assert.equal(missing.length,0);
 }
 assert.equal(affine,25);
 // On a partial graph, count the minimum number of slopes used.
 let partial=[0,0,9,9,9,9],terminal=[0,0,9,9,9,9];
 for(let mask=1;mask<32;mask++){
   let x=F.filter(i=>(mask>>i)&1), n=x.length;
   if(n<2)continue;
   for(let u=0;u<5**n;u++){
     let a=fromNumber(u).slice(0,n);
     let L=F.map(s=>count(x.map((t,i)=>mod(a[i]-s*t))));
     if(L.slice(1).some(l=>Math.max(...l)>2))continue;
     let used=L.filter(l=>Math.max(...l)>1).length;
     if(new Set(a).size>1)partial[n]=Math.min(partial[n],used-Number(Math.max(...L[0])>1));
     if(Math.max(...L[0])<=2)terminal[n]=Math.min(terminal[n],used);
   }
 }
 assert.deepEqual(terminal.slice(2),[1,3,4,5]);
 assert.deepEqual(partial.slice(2),[1,2,3,4]);
 return patterns;
}

// Multiplicities on five vertical lines for a set with no nonvertical triple.
// A vector n is stored as the integer sum of n[i] * 6**i.
const projectionTable=()=>{
let F=[0,1,2,3,4],good=new Set(),vis=new Int8Array(25),off=F.flatMap(i=>F.map(j=>F.map(s=>5*s+(j+25-i*s)%5)))
function go(x,k,wt,key){if(k===0)good.add(key);
 for(let y=k;y<5;y++){let idx=off[x*5+y]
 if(idx.some(i=>vis[i]===2))continue; for(let i of idx)vis[i]++
 go(x,y+1,wt,key+wt)
 for(let i of idx)vis[i]--
 }
 if(x<4)go(x+1,0,wt*6,key)
 else good.add(key)
}
go(0,0,1,0)
return [...good]
};

// Place five rows. Restrict the first row by the affine transformations
// of the output digit. Discard forbidden projections as soon as possible.
const makeProfiles=(good)=>{
let F=[0,1,2,3,4], options=[],G=new Uint8Array(7776)
for(let q of good)G[q]=1
for(let m of [4,3,2])for(let i of F)for(let j of F)if(i!==j&&(m!==2||j<i)){
 let a=[0,0,0,0,0];a[i]=m;a[j]=m===2?2:5-m;if(m===2)a[(3*(i+j))%5]=1;options.push(a)
}
for(let i of F)options.push(F.map(j=>i===j?5:0))
let profiles=[],cur=[]
let add=F.map(i=>options.map(v=>F.slice(1).flatMap(s=>F.map(t=>6**i*v[(s*i+t)%5]))))
let work=new Uint16Array(20)
function go(i){
if(i===5){profiles.push(cur.join(''));return}
outer:for(let u=0;u<55;u++){
 if(!i&&![0,20,46,50].includes(u))continue
 let a=add[i][u]
 for(let k=0;k<20;k++)if(!G[work[k]+a[k]])continue outer;
 for(let k=0;k<20;k++)work[k]+=a[k];cur.push(String.fromCharCode(65+u))
 go(i+1)
 for(let k=0;k<20;k++)work[k]-=a[k];cur.pop()
}
}
go(0)
return {profiles,options}
};

const patterns=digitTest(), good=projectionTable();
const {profiles,options}=makeProfiles(good);
assert.equal(patterns.size,55);
assert(options.every(a=>patterns.has(a.join(""))));
assert.equal(profiles.length,8641);
assert.equal(good.length,512);
const decode=p=>[...p].map(c=>options[c.charCodeAt(0)-65]);
const variable=profiles.filter(p=>decode(p).every(v=>Math.max(...v)<5));
const conics=variable.filter(p=>decode(p).every(v=>Math.max(...v)===2));
assert.equal(variable.length,779);
assert.equal(conics.length,11);
const free=(A,i,h)=>nonzero.filter(s=>!F.some(j=>j!==i&&A[j][mod(h+s*(j-i))]));
const forced=(A,i,h)=>A[i][h]>1 && free(A,i,h).length < A[i][h]-1;
const masses=A=>F.map(h=>total(A.map(a=>a[h])));
const hueCount=A=>masses(A).filter(Boolean).length;
console.log("Profiles", {digits:patterns.size, projections:good.length, all:profiles.length, variable:variable.length, all221:conics.length});

// Lifted triples. Each row of shape 32 or 221 has a center and an
// orientation. Subtract the known offsets to obtain constraints on the
// centers and the next output digit of every occupied cell.
const orientations=(A)=>{
let F=[0,1,2,3,4],possible=[]
let U=A.map((a,i)=>a.indexOf(2))
for(let l=0;l<32;l++){
 let w=(i,h)=>A[i][h]==1?0:(l>>i&1?1:2)*(U[i]===h?1:2)
 let rel=[],ok=true;
 for(let s=1;s<5;s++)for(let t of F){
 let idx=F.filter(i=>A[i][(t+s*i)%5]>0)
 for(let i of idx)for(let j of idx)if(j>i)for(let k of idx)if(k>j){
   let used=new Set([0])
   let r=[i,j,k].map((x,z)=>{
    let y=(t+s*x)%5,c=[j-k,k-i,i-j][z],W=c*s*w(x,y)
    used=new Set([...used].flatMap(a=>[(a+W+200)%5,(a-W+200)%5,...(A[x][y]===3?[a]:[])]))
    return [x,y,c]
   })
   let allow=F.filter(u=>!used.has(u))
   if(!allow.length)ok=false
   rel.push({r,s,t,allow})
 }
 }
 if(ok)possible.push([l,rel])
}
return possible
};

// Solve the all-221 constraints by row reduction modulo five. The two
// input centers and two output digits fixed at zero are affine normalizations.
const eliminate=(A,rels)=>{
let F=[0,1,2,3,4],list=F.flatMap(i=>F.filter(h=>A[i][h]).map(h=>i*5+h)),base=[]
let reduce=(c)=>{for(let [x,v] of base)if(c[x]){let m=c[x];c=c.map((u,k)=>(u+25-m*v[k])%5)}return c}
let add=c=>{c=reduce(c.map(v=>(v+500)%5));let x=c.findIndex(v=>v);if(x===-1)return;let m=c[x]**3%5; base.push([x,c.map(y=>y*m%5)])}
for(let j of [0,1,5,6])add(Array.from({length:21},(_,i)=>+(i===j)))
for(let {r,s,t,allow} of rels)if(allow.length==1){
 let a=Array(21).fill(0)
 for(let [i,h,c] of r){
 a[5+list.indexOf(i*5+h)]+=c
 a[i]-=s*c
 a[20]-=c*Math.floor((t+s*i)/5)
 }
 add(a)
}
if(base.some(([x])=>x===20))return "contradiction"
let free=Array.from({length:20},(_,i)=>i).filter(i=>!base.some(([x])=>x==i))
assert(free.length<=8)
let tests=rels.map(({r,s,t,allow})=>{
 let a=Array(21).fill(0)
 for(let [i,h,c] of r){
 a[5+list.indexOf(i*5+h)]+=c
 a[i]-=s*c
 a[20]-=c*Math.floor((t+s*i)/5)
 }
 return [reduce(a.map(v=>(v+500)%5)),allow]
}).filter(([a,b])=>b.length>1)

let solutions=[]
for(let u=0;u<5**free.length;u++){
 let v=Array(21).fill(0);v[20]=1;free.forEach((x,i)=>v[x]=Math.floor(u/5**i)%5)
 if(tests.some(([a,b])=>!b.includes(a.reduce((s,x,k)=>s+x*v[k],0)%5)))continue
 for(let [i,a] of [...base].reverse())v[i]=(500-a.reduce((s,x,k)=>s+x*v[k],0))%5
 let Y=A.map((a,i)=>F.map(h=>a[h]?v[5+list.indexOf(i*5+h)]:-1))

 if(!rels.every(({r,s,t,allow})=>allow.includes((500+r.reduce((u,[i,h,c])=>u+c*(Y[i][h]-s*v[i]-Math.floor((t+s*i)/5)),0))%5)))continue
 solutions.push([v.slice(0,5),Y])
}
return {free,solutions}
};
let orientationsChecked=0;
for(let p of conics){
 let A=decode(p);
 for(let i of F)for(let h of F)if(A[i][h]>1)assert(forced(A,i,h));
 for(let [,rel] of orientations(A)){
   assert(rel.every(t=>t.allow.length!==1||t.allow[0]===0));
   let ans=eliminate(A,rel);
   assert(ans==="contradiction" || ans.solutions.length===0);
   orientationsChecked++;
 }
}
console.log("No lift of an all-221 profile.", {orientationsChecked});

// The special direction forced by an outside point gives projection
// sizes at most five, hence exactly five on all five parallel lines.
let balanced=[];
for(let p of profiles){
 let A=decode(p);
 if(nonzero.some(s=>F.every(t=>total(F.map(i=>A[i][mod(t+s*i)]))===5))){
   assert(A.every(v=>v.join("")===A[0].join("")));
   balanced.push(p);
 }
}
assert.equal(balanced.length,4);
console.log("Balanced profiles",balanced);

// Opposite first branches. Every variable profile other than 221 has
// a forced triple or quadruple. In the two-color case without a forced
// quadruple every row must have multiplicities 3 and 2.
for(let p of variable){
 if(conics.includes(p))continue;
 let A=decode(p), max=0;
 for(let i of F)for(let y of F)if(forced(A,i,y))max=Math.max(max,A[i][y]);
 assert(max>=3);
 if(max===3&&hueCount(A)===2)assert(A.every(a=>Math.max(...a)===3));
}

// A shared first color in the variable second digit case. Three rows
// of five points with a common forbidden terminal slope.
const threeRows=(O,good)=>{
let F=[0,1,2,3,4],G=new Set(good),out=[]
for(let j of [0,20,46])for(let b of O)for(let c of O){
 let A=[O[j],b,c],mask=31
 for(let i=0;i<3;i++)for(let y of F)if(A[i][y]>=2){
 let f=F.filter(s=>A.some((a,r)=>r!==i&&a[(y+s*(r-i)+25)%5]))
 let cap=5-(A[i][y]==2?1:A[i][y])
 if(f.length>cap)mask=0;
 if(f.length===cap)mask&=f.reduce((m,i)=>m|1<<i,0)
 }
 if(!mask)continue
 if(F.some(s=>F.some(t=>!G.has(A.reduce((k,a,i)=>k+a[(s*i+t)%5]*6**i,0)))))continue
 out.push({A,mask})
}
return out
};
let seen=new Set(), triples=threeRows(options.slice(0,50),good);
for(let {A,mask} of triples)for(let s of F)if(mask>>s&1){
 let pattern=F.map(h=>A.map((v,j)=>v[mod(h+s*j)]).filter(Boolean).sort().join("")).sort().join("/");
 assert(["11/12/2/22/22","1/1/122/22/22"].includes(pattern));
 seen.add(pattern);
}
assert.equal(triples.length,25);
console.log("Projected triples",Array.from(seen));

// If the next-digit supports of one color are disjoint between rows,
// enumerate their multiplicities. Also allow the shared-color exception.
const secondDigit=(profiles,options,good)=>{
let F=[0,1,2,3,4],sets=Array.from({length:5},()=>Array.from({length:16},()=>new Set())), G=new Set(good)
function calc(count,xs,as,ban){
 if(xs.length==count){
   let card=F.map(u=>as.filter(a=>a==u).length),key=card.join('')
   for(let r=0;r<16;r++) if(!(ban&r))sets[count][r].add(key)
   return
 }
 for(let x=(xs.at(-1)??-1)+1;x<5;x++)outer: for(let y of F){
    let m=ban,t=0
    for(let i=0;i<xs.length;i++)if(as[i]!=y){
      let s=(25+y-as[i])*(x-xs[i])**3%5,v=1<<(s-1)
      if(t&v)continue outer
      t|=v;m|=v
    }
    calc(count,[...xs,x],[...as,y],m)
 }
}
for(let c=0;c<=4;c++)calc(c,[],[],0)
let memory=new Map()
function valid(h,A){
 let n=A.map(a=>a[h]),forb=F.map(i=>F.slice(1).reduce((m,s)=>F.some(k=>k!==i&&A[k][(25+h+s*(k-i))%5])?m|(1<<(s-1)):m,0))
 if(n.every((k,i)=>k<3||n.every((l,j)=>j===i||l<=1)))return true
 let str=n.map((x,i)=>x?x+5*forb[i]:0).join('.')
 if(memory.has(str))return memory.get(str)
 let ar=[],occ=[0,0,0,0,0]
 function go(i){
  if(i==5){
    for(let j of F)for(let y of F)if(ar[j][y]>=3){
      let ss=F.slice(1).filter(s=>F.some(k=>k!==j&&ar[k][(25+y+s*(k-j))%5]>0))
      if(ss.length>(ar[j][y]==3?1:0))return false
    }
    for(let s=1;s<5;s++)for(let t of F){
      let k=0
      for(let u of F)k+=6**u*ar[u][(s*u+t)%5]
      if(!G.has(k))return false
    }
    return true
  }
  for(let key of sets[n[i]][forb[i]]){
   if(F.some(u=>key[u]>0&&occ[u]))continue
   let c=Array.from(key,Number);ar.push(c)
   for(let u of F)occ[u]+=c[u]
   if(go(i+1))return true
   ar.pop();for(let u of F)occ[u]-=c[u]
  }
  return false
 }
 let ans=go(0)
 memory.set(str,ans)
 return ans
}
let output=[]
for(let p of profiles){
 let A=[...p].map(c=>options[c.charCodeAt(0)-65])
 if(F.every(t=>valid(t,A)))output.push(p)
}
return output
};
assert.deepEqual(secondDigit(variable,options,good),conics);
console.log("Second digit test leaves only the excluded all-221 profiles.");

// The first two digits are constant. For each of the five first input
// branches, solve independent necessary conditions for each color.
// In a mask, bit s!=0 is an external slope at the penultimate level.
// Bit 0 allows a terminal constraint from an outside copy of the color.
// We use just one such terminal direction, normalized to zero.
// The last digit needs at least 1,3,4,5 slopes on 2,3,4,5 inputs.
const localTests=(P,O,G,maskList,cut=Infinity)=>{
const F=[0,1,2,3,4],good=new Uint8Array(7776),W=[1,6,36,216,1296]
for(let k of G)good[k]=1
const opts=Array.from({length:6},()=>Array.from({length:32},()=>new Set()))
const refs=new Map()
function step(xs,ys,ban){
 let n=xs.length, v=F.map(u=>ys.filter(y=>y===u).length), code=v.join('')
 refs.set(code,v)
 for(let r=0;r<32;r+=2)if(!(ban&r))opts[n][r].add(code)
 for(let x=(xs.at(-1)??-1)+1;x<5;x++)loop:for(let y of F){
  let b=ban,t=0
  for(let i=0;i<n;i++)if(ys[i]!==y){
    let s=(y-ys[i]+5)*(x-xs[i])**3%5,v=1<<s
    if(t&v)continue loop
    b|=v;t|=v
  }
  step([...xs,x],[...ys,y],b)
 }
}
step([],[],0)
for(let o of opts)for(let r=0;r<32;r+=2)o[r]=[...o[r]].map(k=>refs.get(k)).sort((a,b)=>Math.max(...b)-Math.max(...a))
let memo=new Map(),mc=new Map(),nodes=0
// n[j] copies in a cell. ban[j] records conflicts from other cells
// at the preceding digit. A final step chooses the penultimate digit.
function allow(n,ban,ext,final){
 // previous digit fixed. Choose one increment for each copy at each j.
 let key=ext+':'+n.map((c,i)=>!c?0:c===1?1:c*32+ban[i]).join('.'),cache=final?mc:memo
 if(cache.has(key))return cache.get(key)
 let ord=F.filter(i=>n[i]).sort((a,b)=>n[b]-n[a])
 if(!ord.length)return true
 let values=ord.map(i=>opts[n[i]][ban[i]])
 let grid=F.map(()=>[0,0,0,0,0])
 function run(z){
 if(++nodes>cut)throw Error('budget')
 if(z===ord.length){
  if(final)return true
  for(let h of F){
    let m=grid.map(a=>a[h]), bans=F.map(i=>{
      let t=ext&30
      if(m[i]>1)for(let j of ord)if(i!==j)for(let y of F)if(y!==h&&grid[j][y])t|=1<<((y-h+5)*(j-i+5)**3%5)
      return t
    })
    if(!allow(m,bans,ext&1,true))return false
  }
  return true
 }
 let i=ord[z]
 for(let v of values[z]){
   // Translation of this output digit normalizes the first occupied row.
   if(z===0&&v[0]!==Math.max(...v))continue
   grid[i]=v
   let ok=true
   for(let h of F)if(v[h]){
     for(let s=final?0:1;s<5;s++){
      let total=v[h],code=v[h]*W[i]
      for(let j=0;j<z;j++){
       let l=ord[j],u=grid[l][(h+s*(l-i)+25)%5]
       total+=u; code+=W[l]*u
      }
      if(!good[code]||((ext>>s&1)&&total>5)){ok=false;break}
     }
     if(!ok)break
   }
   if(!ok)continue
   if(final){
    for(let b=0;b<=z&&ok;b++){
     let l=ord[b]
     for(let h of F){
      let m=grid[l][h]; if(m<2)continue
      let used=0
      for(let s of F)if((ext>>s&1)||ord.slice(0,z+1).some(j=>j!==l && grid[j][(h+s*(j-l)+25)%5]))used++
      if(used>[0,0,4,2,1,0][m]){ok=false;break}
     }
    }
   }
   if(ok&&run(z+1))return true
 }
 grid[i]=[0,0,0,0,0]
 return false
 }
 let val=run(0)
 cache.set(key,val);return val
}
let byA=new Map(),res={},dist={}
for(let p of P){
 let A=[...p].map(c=>O[c.charCodeAt(0)-65])
 let blocks=F.map(h=>{
  let n=A.map(a=>a[h]),ban=F.map(i=>{
   let b=0
   if(n[i]>1)for(let j of F)if(i!==j)for(let y of F)if(y!==h&&A[j][y])b|=1<<((y-h+5)*(j-i+5)**3%5)
   return b
  })
  let key=n.map((x,i)=>x?x===1?1:x*32+ban[i]:0).join('.')
  if(!byA.has(key)){
   let arr=[]
   for(let ext of maskList){
    if(allow(n,ban,ext,false))arr.push(ext)
   }
   byA.set(key,arr)
  }
  return [n.reduce((s,x)=>s+x,0),byA.get(key)]
 })
 let k=blocks.filter(([m])=>m).map(([m,b])=>m+':'+b.join(',')).sort().join(';')
 if(blocks.every(([m,b])=>!m||b.length))res[k]=(res[k]||0)+1
 dist[p]=blocks
}
return {res,dist,nodes,seen:byA.size,mc:mc.size,mb:memo.size}
};

const masks=Array.from({length:32},(_,i)=>31-i).filter(i=>bits(i)>=2);
const local=localTests(profiles,options,good,masks);
console.log("Local search", {nodes:local.nodes,firstCache:local.mb,secondCache:local.mc});
let size2=0, size3=0, families={};
for(let p of profiles){
 if(conics.includes(p))continue;
 let A=decode(p);
 if(hueCount(A)===1)continue;
 let R=local.dist[p].filter(([m])=>m);
 if(!R.every(([,ms])=>ms.length))continue;
 size2++;
 if(R.length===2)assert(Math.min(...R.map(([m])=>m))>=8);
 // If a nonzero exterior digit occurs on at least three different
 // slopes, all colors of the branch must pass this next test.
 if(!R.every(([,ms])=>ms.some(s=>bits(s)>=3)))continue;
 size3++;
 const mass=sorted(R.map(([m])=>m)).reverse().join(",");
 families[mass]=(families[mass]||0)+1;
 const heavy=F.filter(h=>A.every(v=>v[h]>=2));
 if(heavy.length===2){
   for(let h of heavy)for(let i of F)assert(forced(A,i,h));
   assert(heavy.some(h=>masses(A)[h]>=11));
 } else if(heavy.length===1){
   assert.equal(mass,"11,8,6");
   for(let i of F)for(let h of F)if(A[i][h]>1)assert(forced(A,i,h));
   assert.equal(orientations(A).length,0);
 } else {
   assert.equal(mass,"10,10,5");
   assert(A.every(v=>Math.max(...v)===5));
   assert(R.some(([,ms])=>!ms.includes(30)));
 }
}
console.log("Survivors before orientation and privacy tests", {size2,size3,families});
// The variable second-digit case also needs the two balanced binary
// profiles with no horizontal exposure at this level.
for(let p of balanced){
 let A=decode(p);
 if(hueCount(A)!==2)continue;
 let [m,bans]=local.dist[p].find(([m])=>m>=15);
 assert(bans.every(s=>bits(s&30)<=2));
}

// Two sets with at least two elements each allow at most two translations
// keeping them disjoint. With total size five there is at most one.
for(let a=1;a<32;a++)for(let b=1;b<32;b++)if(bits(a)>=2&&bits(b)>=1){
 let t=F.filter(s=>F.every(i=>!(a>>i&1)||!(b>>mod(i+s)&1)));
 assert(t.length<=Math.max(0,6-bits(a)-bits(b)));
}

// Nonhorizontal lines through three heavy cells cannot include a
// distinguished cell of size >=11. Enumerate the two labels in each
// column, with the first distinguished label 0 and the other 1.
const heavySupports=()=>{
let F=[0,1,2,3,4],H=F.flatMap(i=>F.filter(j=>j!==i).map(j=>[i,j])),arr=[],A=[]
function go(r){
 if(r==5){arr.push(A.map(a=>[...a]));return}
 for(let [i,j] of r?H:[[0,1]]){
 A.push([i,j]);let ok=true
 for(let h of [i,j])if(h>=0)for(let s of [1,2,3,4]){
   let w=A.map(([a,b],u)=>{let y=(h+s*(u-r)+25)%5;return a==y?2:b==y?1:0})
   if(w.filter(x=>x).length>=3&&(w.includes(2)||w.filter(x=>x).length>3))ok=false
 }
 if(ok)go(r+1)
 A.pop()
 }
}
go(0)
return arr
};
const high=heavySupports();
assert.equal(high.length,16);
assert(high.every(A=>A.every(([i,j])=>i+j===1)));
console.log("All heavy supports have two common colors.", {choices:high.length});

// A constant branch facing at least two other colors cannot have
// a repeated row of type 41 in the local test.
assert.equal(local.dist["AAAAA"][0][1].length,0);
// Mix one to three constant branches with at least two varying branches.
const smallMixtures=()=>{
const F=[0,1,2,3,4],out=[]
// Sort the rows by type, then relabel the input by an affine map. For one,
// two or three constant branches their indices can be made 0..c-1.
const all=F.flatMap(i=>F.filter(j=>j!==i).map(j=>[i,j]))
for(let c=1;c<=3;c++){
 let rows=[]
 function go(i){
  if(i==5){out.push(rows.map(a=>[...a]));return}
  for(let pair of i?all:[[0,1]]){
   if(i>=c && (pair[0]>pair[1]||rows.slice(0,c).some(a=>pair.some(h=>a.includes(h)))))continue
   rows.push(pair);
   let ok=F.slice(0,Math.min(rows.length,c)).every(j=>{
    let h=rows[j][0]
    return new Set(rows.flatMap((row,l)=>l===j?[]:row.map(t=>((t-h+5)*(l-j+5)**3)%5)).filter(Boolean)).size<=2
   })
   if(ok)go(i+1)
   rows.pop()
  }
 }
 go(0)
}
return out
};
// Four constant branches also obey the no-heavy-triple rule.
const fourConstants=()=>{
let F=[0,1,2,3,4],H=F.flatMap(i=>F.filter(j=>j!==i).map(j=>[i,j])),arr=[],A=[]
function go(r){
 if(r==4){if(F.slice(0,4).every(i=>{let h=A[i][0];return new Set(A.flatMap((row,l)=>l===i?[]:row.map(t=>((t-h+5)*(l-i+5)**3)%5)).filter(Boolean)).size<=2}))arr.push(A.map(a=>[...a]));return}
 for(let [i,j] of r?H:[[0,1]]){
 A.push([i,j]);let ok=true
 for(let h of [i,j])if(h>=0)for(let s of [1,2,3,4]){
   let w=A.map(([a,b],u)=>{let y=(h+s*(u-r)+25)%5;return a==y?2:b==y?1:0})
   if(w.filter(x=>x).length>=3&&(w.includes(2)||w.filter(x=>x).length>3))ok=false
 }
 if(ok)go(r+1)
 A.pop()
 }
}
go(0)
return arr
};
assert.equal(smallMixtures().length,0);
assert.equal(fourConstants().length,0);
console.log("No mixture of constant and variable branches survives.");
console.log("Finite tests passed. See width-125.md for the argument and its verification status.");
