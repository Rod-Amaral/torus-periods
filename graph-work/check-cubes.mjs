// Independent finite-field and geometric checks for TorusPrimeCubes.lean.
// Run with --csv 11 to print 2,662 points at the least height for width 1,331.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { execFileSync } from "node:child_process";

const range = n => Array.from({length:n}, (_,i) => i);
const mod = (x,k) => (x%k+k)%k;
function design(p) {
  const F=range(p), red=x=>mod(x,p);
  const inverse=F.map(x=>F.find(y=>red(x*y)===1));
  const roots=F.map(x=>F.find(y=>red(y*y)===x));
  const sq=x=>roots[red(x)]!==undefined;
  const d=F.find(x=>!sq(x));
  assert(d);
  const A=F.map(x=>Number(sq(x*x-d))), B=[];
  let c;
  const missing=e=>F.filter(u=>sq(u*u-e));
  const [v,s,t]=missing(d);
  function slope(y,z) { return red((y-v)*inverse[red(y-z)]); }
  c=slope(s,t)===2 ? slope(t,s) : slope(s,t);
  assert(c>=3);
  for (const a of [0,1]) {
    const e=a===0?d:1, U=F.filter(x=>A[x]===a);
    const M=missing(e);
    const u=M.find(v=>F.some(k=>k!==0 && M.includes(red(v+k*(c-a))) && M.includes(red(v+k*(c-a-1)))));
    const k=F.find(k=>k!==0 && M.includes(red(u+k*(c-a))) && M.includes(red(u+k*(c-a-1))));
    assert(u!==undefined && k!==undefined);
    const root=x=>roots[red(e*(x*x-d))];
    const o=U[0], b=root(o);
    for(const x of U) {
      let y=root(x);
      if(x!==o && sq((y-b)**2-e*(x-o)**2)) y=red(-y);
      assert.equal(red(y*y-e*(x*x-d)),0);
      B[x]=red((y-u*x)*inverse[k]);
    }
    for (const x of U) {
      const seen=new Set([0,c-a,c-a-1]);
      for (const y of U) if (x!==y) {
        const slope=red((B[y]-B[x])*inverse[red(y-x)]);
        assert(!seen.has(slope));
        seen.add(slope);
      }
    }
  }
  return (x)=>{
    const i=x%p, j=Math.floor(x/p)%p, left=i<=red(-i);
    const gap=red(-2*i)||1;
    return red(i*i) + p**2*(left?A[j]:red(c-A[j])) +
      p**3*red((left?1:-1)*B[j]*inverse[gap]);
  };
}

function check(p, csv=false) {
  const block=design(p);
  const m=p**3,n=p**7;
  assert(Number.isSafeInteger(n*m));
  const points=[];
  for(let x=0;x<m;++x) {
    const k=Math.floor(x/(p*p)), y=p*(block(x)+p**5*(k*k%p));
    assert(0<=y && y+1<n);
    points.push([x,y],[x,y+1]);
  }
  assert.equal(new Set(points.map(([x,y])=>x*n+y)).size,2*m);
  let count=0;
  function verify(key) {
    const buckets=new Map();
    for (const [x,y] of points) {
      const b=key(x,y), size=(buckets.get(b)||0)+1;
      assert(size<3);
      buckets.set(b,size);
    }
    ++count;
  }
  for(let t=0;t<m;++t) {
    verify((x,y)=>mod(x-t*y,m));
    if (t%p!==0) for (const d of [1,2,3]) {
      const v=p**d;
      verify((x,y)=>y%v+v*mod(x-t*Math.floor(y/v),m));
    }
    verify((x,y)=>mod(y-p**4*t*x,n));
  }
  assert.equal(count,5*m-3*p*p);
  // Column order and ordinate choices are deterministic for the published CSV.
  const text = "x,y\n" + points.map(row=>row.join(",")).join("\n") + "\n";
  if (p===11 && !csv) {
    const saved=readFileSync(new URL("../output/width1331.csv",import.meta.url),"utf8");
    assert.equal(text,saved.replace(/\r/g,""));
  }
  if (csv) {
    process.stdout.write(text);
  } else console.log(`p=${p}: ${points.length} points on ${m} x ${n}, checked ${count} directions.`);
}
if(process.argv[2]==="--csv") {
  const p=Number(process.argv[3]);
  assert([7,11,13].includes(p));
  check(p,true);
} else {
  const primes=range(100).filter(x=>x>=7 && range(x).every(i=>i<2 || x%i!==0));
  for (const p of primes) design(p);
  console.log(`Checked the two conic arcs and forbidden slopes for all ${primes.length} primes from 7 to 97.`);
  for (const p of [7,11,13]) check(p);
  const cli=fileURLToPath(new URL("../cap.mjs",import.meta.url));
  const result=m=>execFileSync(process.execPath,[cli,String(m)],{encoding:"utf8"});
  const exactResult = (width, expected) => {
    const report = result(width);
    const match = report.match(/^Least period = (\d+)\.$/m);
    assert.ok(match, report);
    assert.equal(BigInt(match[1]), expected, String(width));
  };
  for(const p of [7n,11n,13n,97n]) {
    exactResult(p**3n, p**7n);
  }
  const exact = [
    [46n,16928n], [81n,59049n], [159n,682587n],
    [8n,32n], [27n,2187n], [125n,390625n], [116n,107648n], [232n,430592n],
    [531n,22838841n], [1593n,205549569n], [2425n,735078125n],
    [6713n,15457078567n], [10511n,2541065783n], [30371n,1227711260171n],
    [237013n,134876564367769n], [31375n,3076220703125n], [78875n,97207275390625n]
  ];
  for (const [width, least] of exact) {
    exactResult(width, least);
  }
  for (const [width, low, high] of [
    [5n**4n,5n**9n,5n**11n],
    [11n**4n,11n**9n,11n**10n], [77n**3n,77n**7n,7n**11n*11n**9n],
    [250n,2n*5n**8n,2n**8n*5n**8n]
  ]) {
    assert(result(width).includes(low + " | least period | " + high),String(width));
  }
  // The prime 241 falls below the condition 2 * 125 < p in the product rule.
  assert.match(result(125n*241n), /^Proved divisibilities: 22687890625 \| least period \| 683472705078125$/m);
  console.log("Verified the width-1331 CSV and 26 calculator results, including mixed widths.");
}
