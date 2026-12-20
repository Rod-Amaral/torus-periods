// Check the small table and all the directions of the full 54-point example.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const mod = (x,k) => (x % k + k) % k;
const src = readFileSync(new URL("../TorusShortCubes.lean", import.meta.url), "utf8");
const f = src.match(/ternary : Table 3 where\s+data := #\[([\d,\s]+)\]/)[1].split(",").map(Number);
assert.equal(f.length,9);

function gcd(a,b) { return b ? gcd(b,a%b) : Math.abs(a); }

let pairs=0, triples=0;
for (let i=0; i<9; ++i) for (let j=i+1; j<9; ++j) {
  const u = j-i, v = f[j]-f[i], q = gcd(u,9);
  assert(v%q===0 && v%(27*q)!==0);
  pairs++;
  for (let k=j+1; k<9; ++k) {
    const s = k-i, t = f[k]-f[i], d = gcd(81,gcd(t,v));
    assert(81*u%(9*d)===0 && 81*s%(9*d)===0 && (u*t-s*v)%(9*d)!==0);
    triples++;
  }
}
assert.equal(pairs,36);
assert.equal(triples,84);
const m=27,n=2187,points=[];
for (let x=0;x<m;++x) {
  const k = Math.floor(x/9);
  const z = f[x%9]+243*(k*k%3);
  for (const tag of [0,1]) points.push([x,3*z+tag]);
}
assert.equal(new Set(points.map(([x,y])=>x*n+y)).size,54);
assert(points.every(([x,y])=>0<=x && x<m && 0<=y && y<n));

// Either a primitive generator has vertical unit coordinate, or we
// normalize the horizontal unit to one and use slope b divisible by 3.
// For that slope, y-bx is a complete coset invariant modulo gcd(n,bm).
let directions=0;
function check(key) {
  const counts=new Map();
  for (const [x,y] of points) {
    const u=key(x,y);
    counts.set(u,(counts.get(u) || 0)+1);
  }
  assert(Math.max(...counts.values())<=2);
  directions++;
}
for (let t=0;t<m;t++) check((x,y)=>mod(x-t*y,m));
const seen=new Set();
for (let b=0;b<n;b+=3) {
  const d=gcd(n,b*m), k=[d,b%d].join(",");
  if (seen.has(k)) continue;
  seen.add(k);
  check((x,y)=>mod(y-b*x,d));
}
assert.equal(directions,108);
const csv="x,y\n"+points.map(row=>row.join(",")).join("\n")+"\n";
if (process.argv[2]==="--csv") process.stdout.write(csv);
else {
  assert.equal(csv,readFileSync(new URL("../output/width27.csv",import.meta.url),"utf8").replace(/\r\n/g,"\n"));
  console.log("Verified",pairs,"pair tests,",triples,"triple tests and",points.length,"points in",directions,"directions.");
}
