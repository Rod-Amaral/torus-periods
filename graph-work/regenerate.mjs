// Run with Node.js. Regenerate the finite proof data in memory and compare it
// with all ten Lean files. No part of the proof relies on trusting this program.
import { readFileSync } from 'node:fs'
import { strict as assert } from 'node:assert'

// Small fields. Find two finite shared points, or an odd cycle in the
// graph whose edges are secants meeting the other conic.
const cycles = (p,mode)=>{
 let R=Array.from({length:p},(_,i)=>i), M=x=>((x%p)+p)%p,Cnt={},data=[],e=0;
 for(let a of R)for(let b of R)for(let d of R){
   let H=t=>M(a+b*t+d*t*t),P=t=>M(a*t*t+b*t+d),priv=t=>mode?M(t**3-a*t*t-b*t-d):M(t*t-P(t));
   let roots=R.filter(i=>!priv(i)),valid=R.filter(priv);
   function solve(s){
     let inc=(x,y,t)=>mode?M(H(t)-(x+y)+x*y*t):s?M(t*t-P(x)-(a*(x+y)+b)*(t-x)):M(P(t)-(x+y)*t+x*y);
     let f=R.map(x=>R.map(y=>x==y?-1:R.find(t=>!inc(x,y,t))??-1))
     function go(n,vs,ws){
       let u=vs.at(-1),v=vs[0];
       if(n==vs.length)return f[u][v]>=0?[...vs,...ws,f[u][v]]:null
       for(let j of valid)if(f[u][j]>=0&&!vs.includes(j)){let r=go(n,[...vs,j],[...ws,f[u][j]]);if(r)return r}
     }
     for(let n of [3,5])for(let i of valid){let r=go(n,[i],[]);if(r)return [n+(s?1:0),...r]}
   }
   let cert=!(mode?d:a)?[0]:roots.length>=2?[1,roots[0],roots[1]]:solve(false)||(!mode&&solve(true))
   if(!cert){e++;continue}
   Cnt[cert[0]]=(Cnt[cert[0]]||0)+1;data.push(cert)
 }
 return {Cnt,e,data}
}

// Form the labelled triples on the private points. The indices
// 0 through p-1 refer to the first conic, p through 2p-1 to the other.
const graph = (p,m,a,b,d)=>{
let R=Array.from({length:p},(_,i)=>i), M=x=>((x%p)+p)%p
let P=t=>a*t*t+b*t+d,H=t=>a+b*t+d*t*t
let VA=R.filter(i=>M(m?i**3-a*i*i-b*i-d:i*i-P(i))), VB=R.filter(i=>M(m?1-i*H(i):i*i-P(i))).map(i=>i+p)
let V=VA.concat(VB), L=[]
let A=(x,y,t)=>M(m?H(t)-(x+y)+x*y*t:P(t)-(x+y)*t+x*y)
let B=(x,y,t)=>M(m?t*t-(a-d*x*y)*t-b-d*(x+y):t*t-P(x)-(a*(x+y)+b)*(t-x))
for(let x of VA)for(let y of VA)if(x<y)for(let z of VB)if(!A(x,y,z-p))L.push([x,y,z])
for(let x of VB)for(let y of VB)if(x<y)for(let z of VA)if(!B(x-p,y-p,z))L.push([x,y,z])
return {p,V,L,n:VA.length}
}

// On the triple x,y,z the bit on z must equal the common bit
// if x and y agree. Complementing every bit preserves this rule.
// Branch on a new bit only after propagation has stopped.
const search = ({p,V,L,n},start)=>{
let adj=Array.from({length:2*p},()=>[])
for(let t of L)for(let i of t)adj[i].push(t)
let nodes=0,steps=0,maxd=0,ans=[],by=[...V].sort((a,b)=>adj[b].length-adj[a].length)
function visit(bits,g,depth){
  nodes++; if(depth>maxd)maxd=depth
  let trace=[]
  while(g.length){
    let u=g.shift()
    for(let [x,y,z] of adj[u]){
      let h
      if(bits[x]>=0&&bits[x]===bits[y]){
       if(bits[z]===bits[x])continue
       if(bits[z]>=0){steps++;return [trace,[x,y,z]]}
       h=z;bits[z]=bits[x]
      }else if(bits[z]>=0&&bits[x]>=0&&bits[x]!==bits[z]){
       if(bits[y]>=0)continue
       h=y;bits[y]=bits[z]
      }else if(bits[z]>=0&&bits[y]>=0&&bits[y]!==bits[z]){
       if(bits[x]>=0)continue
       h=x;bits[x]=bits[z]
      }else continue
      steps++;trace.push([x,y,z,h]);g.push(h)
    }
  }
  if(V.every(i=>bits[i]>=0)){
    if(V.some(i=>bits[i]))ans.push(bits)
    return [trace,[]]
  }
  let best=-1,sc=-1
  for(let i of by)if(bits[i]<0){
   let score=adj[i].reduce((s,t)=>s+(t.some(q=>bits[q]>=0)?(t[2]==i?2:1):0),0)
   if(score>sc){sc=score;best=i}
  }
  let nxt=b=>{let c=bits.slice();c[best]=b;return visit(c,[best],depth+1)}
  return [trace,[best,nxt(0),nxt(1)]]
}
let c=Array(2*p).fill(-1),i=start??by[0];c[i]=0;let tree=visit(c,[],0)
return {tree,nodes,steps,maxd,ans,i}
}

// Drop deductions unused by the contradiction. A proof command uses
// the low two bits for its opcode, then row, value, and three 5-bit
// parameters. Branches instead store a 10-bit skip after the first
// parameter. The initial six bits fix one point to false.
const pack = (g,r)=>{
let {p,V}=g;let bit=i=>+(i>=p)
let step=(x,y,z,op,b)=> op+4*bit(x)+8*b+16*(x%p)+512*(y%p)+16384*(z%p)
function visit([trace,e],bits){
 let body=[],req
 let ops=[]
 for(let [x,y,z,h] of trace){
   if(h==x)[x,y]=[y,x]
   if(h==z)bits[h]=bits[x];else bits[h]=bits[z]
   ops.push([x,y,z,h,bits[h]])
 }
 if(!e.length){
   if(!V.every(i=>bits[i]===0))throw Error("bad leaf")
   body=[3];req=new Set(V)
 }else if(typeof e[1]=="number"){
   let [x,y,z]=e;req=new Set(e)
   if(bits[x]!==bits[y]||bits[y]===bits[z])throw Error("conflict")
   body=[step(x,y,z,0,bits[x])]
 }else{
   let [i,a,b]=e
   let f=bits.slice(),t=bits.slice();f[i]=0;t[i]=1;
   let A=visit(a,f),B=visit(b,t)
   req=new Set([...A.req,...B.req]);req.delete(i)
   body=[2+4*bit(i)+16*(i%p)+512*A.body.length,...A.body,...B.body]
 }
 for(let [x,y,z,h,v] of ops.reverse())if(req.has(h)){
  req.delete(h);req.add(x);req.add(h==z?y:z)
  body.unshift(step(x,y,z,h==z?0:1,v))
 }
 return {body,req}
}
let bits=Array(2*p).fill(-1);bits[r.i]=0;
let {body,req}=visit(r.tree,bits)
if(req.size>1||!req.has(r.i))throw Error("root")
let num=body.reduceRight((n,c)=>(n<<19n)+BigInt(c),0n)*64n+BigInt(bit(r.i)+2*(r.i%p))
return [body.length,'0x'+num.toString(16)]
}

const proof = (p,m,a,q)=>{
 if((!m&&(!a||a==1&&!q))||(m&&!q))return [0,'0']
 let g=graph(p,m,a,m?1-a-q:q,m?q:0);
 let r=search(g)
 if(r.ans.length)throw Error('multiple')
 return pack(g,r)
}

function compare(name, expected) {
  const src = readFileSync(new URL('../' + name + '.lean', import.meta.url), 'utf8')
  const rows = src.split('List (List ℕ) := ')[1].split('\n\n')[0]
  const actual = JSON.parse(rows.replace(/0x[0-9a-f]+|\b0\b/g, x => JSON.stringify(x)))
  assert.deepEqual(actual, expected)
  console.log(name, 'matched', actual.flat().length, 'entries')
}

for (const p of [11, 13]) for (const m of [0, 1]) {
  const { data, e } = cycles(p, m)
  assert.equal(e, 0)
  assert.equal(data.length, p ** 3)
  const code = s => s.reduceRight((n, d) => (n << 4n) + BigInt(d), 0n)
  const table = Array.from({length:p}, (_, a) => Array.from({length:p}, (_, b) => {
    const start = (a*p+b)*p
    const row = data.slice(start, start+p)
    return '0x'+row.reduceRight((n, s) => (n << 44n) + code(s), 0n).toString(16)
  }))
  compare('TorusFiveBinary'+(m ? 'H' : 'P')+p, table)
}
for (const p of [17, 19, 23]) for (const m of [0, 1]) {
  const table = Array.from({length:p}, (_, a) =>
    Array.from({length:p}, (_, q) => proof(p,m,a,q)[1]))
  compare('TorusFiveDigit'+(m ? 'H' : 'P')+p, table)
}
console.log('All ten certificate tables agree.')
