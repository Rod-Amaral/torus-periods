// Run with Node.js. No packages, network access or file writes are needed.
// Check concrete caps independently of the valuation proof in periods.md.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";

const mod = (x, m) => ((x % m) + m) % m;

function gcd(a, b) {
  a = Math.abs(a);
  while (b) [a, b] = [b, a % b];
  return a;
}

function inverse(a, m) {
  let r = m, s = mod(a, m), u = 0, v = 1;
  while (s) {
    const q = Math.floor(r / s);
    [r, s] = [s, r - q * s];
    [u, v] = [v, u - q * v];
  }
  assert.equal(r, 1);
  return mod(u, m);
}

function factors(n) {
  const result = [];
  for (let p = 2; p * p <= n; p++) {
    if (n % p) continue;
    let a = 0;
    while (n % p === 0) { n /= p; a++; }
    result.push([p, a]);
  }
  if (n > 1) result.push([n, 1]);
  return result;
}

function ceilLog(p, t) {
  let d = 0;
  while (p ** d < t) d++;
  return d;
}

// In a cyclic p-group, one of two elements is a multiple of the other.
// Decide if (v,w) is a multiple of (x,y) by solving the two scalar
// congruences, including the case of zero coordinates.
function multiple(x, y, v, w, m, n) {
  const g = gcd(x, m), h = gcd(y, n);
  if (v % g || w % h) return false;
  const common = gcd(m / g, n / h);
  if (common === 1) return true;
  const t = (v / g) * inverse(x / g, common);
  const u = (w / h) * inverse(y / h, common);
  return (t - u) % common === 0;
}

function collinearityTest(m, n) {
  // Keep the products in the scalar congruence calculations exactly integral.
  assert(m > 0 && n > 0 && Math.max(m, n) <= 2 ** 25);
  const parts = factors(gcd(m, n)).map(([p]) => {
    const power = z => { let q = 1; while (z % (p*q) === 0) q *= p; return q; };
    return [power(m), power(n)];
  });
  return (a, b, c) => {
    const x = b[0]-a[0], y = b[1]-a[1], v = c[0]-a[0], w = c[1]-a[1];
    for (const [r, s] of parts) {
      if (!multiple(x, y, v, w, r, s) && !multiple(v, w, x, y, r, s)) return false;
    }
    return true;
  };
}

// Cross-check the arithmetic test by directly listing every cyclic subgroup
// at the origin on small tori. Translation handles arbitrary base points.
function compareWithEnumeration() {
  let tested = 0;
  for (let m = 1; m <= 10; m++) for (let n = 1; n <= 10; n++) {
    const size = m*n;
    const seen = new Uint8Array(size*size);
    const points = Array.from({length: size}, (_, i) => [Math.floor(i/n), i%n]);
    for (const [dx, dy] of points) {
      const orbit = [];
      let x = 0, y = 0;
      do {
        orbit.push(x*n+y);
        x = (x + dx) % m;
        y = (y + dy) % n;
      } while (x || y);
      for (const u of orbit) for (const v of orbit) seen[u*size+v] = 1;
    }
    const test = collinearityTest(m,n);
    for (let i=0; i<size; i++) for (let j=0; j<size; j++) {
      assert.equal(test(points[0], points[i], points[j]), Boolean(seen[i*size+j]));
      tested++;
    }
  }
  console.log("Collinearity test agreed with direct subgroup enumeration for", tested, "pairs.");
}

const extra = (p, a) => p === 2 ? 2*a-2 : 3*a-2;

function digitMap(x, p, a) {
  let sum = 0;
  for (let j = 0; j < a; j++) {
    const d = x % p;
    const g = (d*d % p) + p*d;
    sum += g * p ** ((p === 2 ? 2 : 3) * j);
    x = Math.floor(x/p);
  }
  return sum;
}

function crt(x, m, y, n) {
  assert(m*n <= 2**25);
  return x + m * mod((y-x)*inverse(m,n),n);
}

function lift({m, n, pts}, p, a, b) {
  const r = p**a, s = p**b;
  const D = ceilLog(p, pts.length);
  assert(b >= D + extra(p, a));
  const result = [];
  for (const [z, [u,v]] of pts.entries()) for (let x=0; x<r; x++) {
    const y = (z + p**D * digitMap(x,p,a)) % s;
    result.push([crt(u,m,x,r), crt(v,n,y,s)]);
  }
  return {m:m*r, n:n*s, pts:result};
}

function fullCap(width) {
  let data = {m:1, n:1, pts:[[0,0],[0,0]]};
  for (const [p,a] of factors(width)) {
    const b = ceilLog(p, 2*width/(p**a)) + extra(p,a);
    data = lift(data,p,a,b);
  }
  assert.equal(data.m, width);
  assert.equal(data.pts.length, 2*width);
  return data;
}

// x^2 - d y^2 = 1 for a nonsquare d gives an affine conic.
function affineConic(p) {
  const squares = new Set(Array.from({length:p}, (_,i) => i*i % p));
  let d = 2;
  while (squares.has(d)) d++;
  const pts = [];
  for (let i=0; i<p; i++) for (let j=0; j<p; j++) {
    if (mod(i*i - d*j*j,p) === 1) pts.push([i,j]);
  }
  assert.equal(pts.length,p+1);
  return {m:p,n:p,pts};
}

let triples = 0, examples = 0;
function check({m,n,pts}) {
  assert.equal(new Set(pts.map(([x,y])=>x*n+y)).size,pts.length);
  assert(pts.every(([x,y])=>Number.isSafeInteger(x) && x>=0 && x<m &&
                           Number.isSafeInteger(y) && y>=0 && y<n));
  const onLine = collinearityTest(m,n);
  for (let i=0; i<pts.length; i++) for (let j=0; j<i; j++) for (let k=0; k<j; k++) {
    if (onLine(pts[i],pts[j],pts[k])) throw new Error(JSON.stringify({m,n,i,j,k}));
    triples++;
  }
  examples++;
  console.log("Verified",pts.length,"points on",m,"x",n);
}

compareWithEnumeration();
for (let m=2; m<=32; m++) check(fullCap(m));
for (const m of [49,58,64,81,86,125]) {
  const data = fullCap(m);
  if (m === 58) {
    const csv = readFileSync(new URL("../output/width58.csv", import.meta.url), "utf8");
    const [header, ...rows] = csv.trim().split(/\r?\n/);
    assert.equal(header, "x,y");
    assert.equal(data.n, 53824);
    assert.equal(rows.length, 116);
    assert.deepEqual(rows.sort(), data.pts.map(pt => pt.join(",")).sort());
  }
  check(data);
}
for (const p of [29,43]) {
  const L = ceilLog(2,p+1);
  check(lift(affineConic(p),2,1,L));
  check(lift(lift({m:1,n:1,pts:[[0,0],[0,0]]},2,1,L),p,1,2));
}
console.log("Passed",examples,"cap checks covering",triples,"triples.");

// Cross-check the printed witnesses from the review draft, reading the actual
// coordinate lists from Lean. Use the cyclic subgroup test above for every triple.
function pointsFromSource(file, name, size) {
  const url = new URL("../proofs/Lifts/" + file + ".lean", import.meta.url);
  const source = readFileSync(url, "utf8").split("def " + name + " (i:ℕ):Point:=")[1];
  const literal = source?.match(/\(\[([\s\d,()]+)\]:List Point\)/);
  assert(literal, "Check the coordinate list format in " + file);
  const pts = Array.from(literal[1].matchAll(/\((\d+),(\d+)\)/g), a => [+a[1], +a[2]]);
  assert.equal(pts.length, size);
  return pts;
}
const before = triples;
check({m:27, n:27, pts:pointsFromSource("TorusFiveArborPlateTwenty", "witness", 20)});
const pts = pointsFromSource("TorusFiveArborDoubleThirty", "point", 60);
check({m:30, n:202500, pts});
// Every tilted column must contain two points, one from each hypothetical sheet.
for (let t=0; t<30; t++) {
  const counts = Array(30).fill(0);
  for (const [x,y] of pts) counts[mod(x-t*y,30)]++;
  assert(counts.every(c => c===2));
}
const cycle = [[0,0,0], [1,24,6], [30,2,16], [4,5,16], [48,21,0]];
for (const [j,[i,t,c]] of cycle.entries()) {
  const next = cycle[(j+1)%cycle.length][0];
  const hits = pts.flatMap(([x,y],k) => mod(x-t*y,30)===c ? [k] : []);
  assert.deepEqual(hits, [i,next].sort((a,b) => a-b));
}
console.log("Two further witnesses passed", triples-before, "triple checks and the width-30 odd cycle checks.");
