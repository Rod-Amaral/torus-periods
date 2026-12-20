// Run with node graph-work/check-minors.mjs. This is a small independent
// check of the integer counts, not a practical large-width evaluator.
// In the tests k,h <= 4 and N <= 12, so all arithmetic is exact in Number.
import assert from "node:assert/strict";

function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return Math.abs(a);
}

function rows(k, h) {
  const R = [];
  for (let i=0; i<k; ++i) for (let j=i+1; j<k; ++j) for (let t=j+1; t<k; ++t) {
    for (let a=0; a<h; ++a) for (let b=0; b<h; ++b) {
      if (gcd(gcd(a,b),h) !== 1) continue;
      const row = Array(k).fill(0);
      row[t] = a;
      row[j] = -b;
      row[i] = b-a;
      R.push(row);
    }
  }
  return R;
}

function det(A) {
  if (!A.length) return 1;
  let d = 0;
  for (let i=0; i<A.length; ++i) {
    if (!A[0][i]) continue;
    const B = A.slice(1).map(row => row.filter((_, j) => i !== j));
    d += (i % 2 ? -1 : 1) * A[0][i] * det(B);
  }
  return d;
}

// Each minor uses a set of positions in R and zero or more identity rows.
// Accumulate its value into every larger selection by a subset gcd transform.
function minors(d, R, k) {
  const N = R.length;
  const A = R.concat(Array.from({length:k}, (_,i) =>
    Array.from({length:k}, (_,j) => i === j ? d : 0)));
  const g = Array(1 << N).fill(0);
  function choose(start, mask, B) {
    if (B.length === k) {
      g[mask] = gcd(g[mask], det(B));
      return;
    }
    for (let i=start; i<=A.length-k+B.length; ++i) {
      choose(i+1, mask | (i < N ? (1 << i) : 0), [...B, A[i]]);
    }
  }
  choose(0, 0, []);
  for (let bit=1; bit<g.length; bit*=2) {
    for (let m=0; m<g.length; ++m) if (m & bit) g[m] = gcd(g[m],g[m ^ bit]);
  }
  return g;
}

function signedSum(u, v, k) {
  const h = u*v/gcd(u,v);
  assert(k <= 4 && h <= 4);
  const R = rows(k, h);
  assert(R.length <= 12);
  const a = minors(u, R, k), b = minors(v, R, k);
  let total = 0;
  for (let mask=0; mask<a.length; ++mask) {
    let sign = 1;
    for (let w=mask; w; w &= w-1) sign = -sign;
    total += sign*a[mask]*b[mask];
  }
  return total;
}

// Reference implementation. Enumerate all cyclic cosets and then every
// ordered k-tuple, including repetitions, without using the row relations.
function direct(u, v, k) {
  const lines = [];
  for (let x=0; x<u; ++x) for (let y=0; y<v; ++y) {
    for (let i=0; i<u; ++i) for (let j=0; j<v; ++j) {
      const line = new Set();
      for (let t=0; t<u*v; ++t) line.add(((x+i*t)%u)*v + (y+j*t)%v);
      lines.push(line);
    }
  }
  function count(P) {
    if (P.length === k) return 1;
    let n=0;
    for (let i=0; i<u*v; ++i) {
      if (lines.some(L => L.has(i) && P.filter(j => L.has(j)).length >= 2)) continue;
      n += count([...P,i]);
    }
    return n;
  }
  return count([]);
}

let cases=0;
for (const [u,v] of [[1,1],[1,2],[2,1],[1,3],[2,2],[3,3],[2,4],[4,2],[4,4]]) {
  for (let k=0; k<=((u<=2 && v<=2) ? 4 : 3); ++k) {
    const n = signedSum(u, v, k);
    assert.equal(n,direct(u,v,k));
    console.log(`C(${u},${v},${k}) = ${n}`);
    ++cases;
  }
}
console.log(`Passed ${cases} determinant counts against direct cyclic-coset enumeration.`);
