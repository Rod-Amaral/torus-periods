// Independent finite checks for the proposed 16/9 direction gap.
// Run with node gap27.cjs. These checks do not prove the mathematical reductions.
"use strict";
const assert = require("node:assert/strict");
const D = [0,1,2], R = [1,2];
const tuples = lists => lists.reduce((a,b) => a.flatMap(x=>b.map(y=>[...x,y])),[[]]);
const words = tuples([D,D,D]);
const hits = (M,i,c,r) => M[(i+1)%3][(c+r)%3]+M[(i+2)%3][(c+3-r)%3];
const rays = (M,i,c) => R.map(r=>hits(M,i,c,r));
const census = row => D.map(c=>row.filter(t=>t===c).length);
const total = M => D.map(c=>M.reduce((n,row)=>n+row[c],0));
const sum = a => a.reduce((x,y)=>x+y,0);
function classify() {
  const count = {six:0,four:0,five:0,rejected:0,overload:0};
  for (const A of words) for (const B of words) {
    if (D.some(i=>A[i]===B[i])) continue;
    const M = D.map(i=>census([A[i],A[i],B[i]]));
    const rep = D.map(i=>rays(M,i,A[i])), single = D.map(i=>rays(M,i,B[i]));
    const peak = D.slice(0,2).map(d=>Math.max(...rep.map(t=>t[d]),...single.map(t=>t[d])));
    if (Math.max(...peak)>3) {count.overload++; continue;}
    if (rep.some(t=>Math.min(...t)>0 && sum(peak)-sum(t)>2)) {count.rejected++; continue;}
    assert(rep.every(t=>Math.min(...t)>0));
    const cert = total(M).slice().sort().join('');
    let good = false;
    for (const c of D) {
      const pairs = D.filter(i=>A[i]===c);
      const full = pairs.every(i=>sum(peak)-sum(rep[i])===2);
      if (cert==="036" && pairs.length===3 && full) {good=true;count.six++;break;}
      if (cert==="144" && pairs.length===1 && total(M)[c]===4 && full) {good=true;count.four++;break;}
      if (cert==="045" && pairs.length===2 && total(M)[c]===5 &&
          pairs.every(i=>sum(peak)-sum(rep[i])===1 &&
            R.some(r=>single.some(t=>t[r-1]>rep[i][r-1])))) {good=true;count.five++;break;}
    }
    assert(good,JSON.stringify({A,B}));
  }
  return count;
}
function inner() {
  for (const wt of [[2,2,2],[2,1,1],[2,2,1]]) for (const word of words) {
    const M = D.map(i=>D.map(c=>c===word[i]?wt[i]:0));
    const obs = D.map(i=>rays(M,i,word[i]));
    if (wt[1]===2 && wt[2]===1) {
      for (const i of [0,1]) assert(obs[i][0]!==1||obs[i][1]!==1);
    } else for (const d of [0,1]) {
      const v = obs.map(t=>t[d]);
      if (Math.max(...v)>3) continue;
      if (wt[1]===2 && !v.every(t=>t%3===v[0]%3)) continue;
      if (wt[1]===1 && Math.max(...v)>v[0] && v[0]!==0) continue;
      assert.equal(v[0]%3,0);
    }
  }
}
function outer() {
  const rows = [];
  for (const [main,side,last] of [[6,3,0],[4,4,1],[5,4,0]])
    for (const c of D) for (const r of R) {
      const row = [];
      row[c]=main;row[(c+r)%3]=side;row[(c+3-r)%3]=last;
      rows.push({row,c});
    }
  let checked=0;
  for (const choice of tuples([rows,rows,rows])) {
    const M = choice.map(obj=>obj.row);
    for(let x=0;x<=9;x++) for(let y=0;y<=9;y++) {
      checked++;
      const passes = choice.every(({row,c},i)=>{
        if (D.some(t=>row[t] && (hits(M,i,t,1)>x || hits(M,i,t,2)>y))) return false;
        const a=x-hits(M,i,c,1),b=y-hits(M,i,c,2);
        if (row[c]===5) return a%3===0 && b%3===0 && (a!==3 || b!==3);
        return a%9===0 && b%9===0;
      });
      assert(!passes,JSON.stringify({choice,x,y}));
    }
  }
  return checked;
}
console.log("Rows of nine inputs",classify());
inner();
console.log("Internal directions checked for the three marked counts");
console.log("Outer cases excluded",outer());
