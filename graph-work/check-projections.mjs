// Compare the local restrictions in TorusFiveColumns with the independent
// enumeration of projected points used in check-125.mjs.
import assert from "node:assert/strict";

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

const permitted=(a)=>{
  const supp=[0,1,2,3,4].filter(i=>a[i])
  const total=a.reduce((s,n)=>s+n,0)
  switch(supp.length){
    case 0:case 1:case 2:return true
    case 3:return total<=6
    case 4:{
      if(Math.max(...a)>2||total>6)return false
      if(total<=5)return true
      const w=a.indexOf(0), pair=supp.filter(i=>a[i]===2)
      return (pair[0]+pair[1]-2*w)%5===0
    }
    default:return total===5
  }
};

const original=new Set(projectionTable());
let count=0;
for(let code=0;code<6**5;code++){
  const n=Array.from({length:5},(_,i)=>Math.floor(code/6**i)%6);
  const allow=permitted(n);
  assert.equal(allow,original.has(code),JSON.stringify(n));
  if(allow) count++;
}
assert.equal(count,512);
console.log("Checked all 7776 profiles. Both methods accept 512. No differences.");
