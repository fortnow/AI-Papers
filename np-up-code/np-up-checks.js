// Finite checks for np-up-round2.md. Run with node np-up-checks.js.
// These test deterministic implications. They do not prove AC0 tail bounds.
"use strict";
const assert = require("node:assert/strict");
let seed = 243151;
function rng(n) {
  seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
  return Math.floor((seed / 4294967296) * n);
}
const bit = (x,i) => (x >>> i) & 1;
const count = a => a.reduce((s,x)=>s+Number(x),0);

// All 3-hat binary games with one guess per player based on the others.
// For each assignment with no decoy hit, every success is sensitive.
let decoys=0, triggers=0;
for(let f=0;f<4096;f++){
  function list(i,s){
    const v = (s & ((1<<i)-1)) | ((s >>> (i+1)) << i);
    return bit(f,4*i+v);
  }
  function hit(s,d){return [0,1,2].some(i=>list(i,s)===bit(d,i));}
  for(let s=0;s<8;s++)for(let d=0;d<8;d++){
    decoys++;
    if(hit(s,d))continue;
    for(let i=0;i<3;i++)if(list(i,s)===bit(s,i)){
      assert(hit(s^(1<<i),d^(1<<i)));
      triggers++;
    }
  }
}
console.log({decoys,triggers});

// Full binary height-4 tree, heap numbering from 1. All 2^15 secrets.
// Build worlds by literal overwrites. Test independence and return identity.
function worlds(s){
  const a = new Uint16Array(16);
  function write(v,special,old){
    const i=bit(s,v-1);
    if(v>=8){
      const j=2*(v-8);
      return (old & ~(3<<j)) | (special ? 1<<(j+i) : 0);
    }
    const left=write(2*v, !special || i!==0, old);
    return write(2*v+1, !special || i!==1, left);
  }
  for(let v=1;v<16;v++)a[v]=write(v,false,a[v>>1]);
  return a;
}
function value(x,v){
  if(v>=16)return bit(x,v-16);
  const l=value(x,2*v),r=value(x,2*v+1);
  return v===1 || (v>=4 && v<8) ? l&r : l|r;
}
let identities=0,independence=0,transfers=0;
for(let s=0;s<32768;s++){
  const o=worlds(s);
  assert.equal(value(o[1],1),1);
  assert.equal(value(o[2],1),0);
  assert.equal(value(o[3],1),0);
  for(let w=2;w<16;w++){
    const t=worlds(s^(1<<(w-1)));
    assert.equal(o[w],t[w]); independence++;
    if(w>=8)continue;
    assert.equal(o[w*2],t[w*2]); assert.equal(o[w*2+1],t[w*2+1]); independence+=2;
    assert.equal(o[w*2+bit(s,w-1)],o[w>>1]); identities++;
    // Exhaust all Boolean functions D on the three local worlds,
    // requiring consistency on equal inputs. Cut off the list at 1.
    for(let f=0;f<8;f++){
      const inputs=[o[w],o[2*w],o[2*w+1]];
      if(inputs.some((z,i)=>inputs.some((y,j)=>y===z && bit(f,i)!==bit(f,j))))continue;
      const D=x=>bit(f,inputs.indexOf(x));
      if(!D(o[w]) || D(o[w>>1]))continue;
      const E=[0,1].filter(i=>!D(o[2*w+i]));
      if(E.length>1)continue;
      assert(E.includes(bit(s,w-1))); transfers++;
    }
  }
}
console.log({identities,independence,transfers});

// Sample nested acceptance predicates. Each instance is an ordered DNF of
// oracle transcripts, each literal testing a named raw point or code key.
// At a world, the key of a false instance has no effect on that world.
let rises=0, falls=0, stable=0, nested=0;
const rows=6,width=5,levels=4,size=rows+width*levels;
const level=i=>i<rows?0:1+Math.floor((i-rows)/width);
const ids=Array.from({length:size},(_,i)=>i);
const names=ids.slice(rows);
for(let trial=0;trial<700;trial++){
  const S=ids.map(()=>rng(4));
  const paths=ids.map(j=>j<rows?[]:Array.from({length:1+rng(5)},()=>{
    const limit=rows+width*(level(j)-1);
    return Array.from({length:1+rng(4)},()=>{
      const i=rng(limit);
      return [i,rng(2)?S[i]:rng(4),!!rng(2)];
    });
  }));
  function run(row,key){
    const live=ids.map(i=>i<rows && i!==row), proof=ids.map(()=>[]);
    for(const j of names){
      const path=paths[j].find(p=>p.every(([i,w,b])=>(live[i] && key[i]===w)===b));
      if(!path)continue;
      live[j]=true;
      for(const [i,w,b] of path){
        proof[j].push([i,w,b,j]);
        if(b && i>=rows)proof[j].push(...proof[i]);
      }
    }
    return {live,proof};
  }
  const center=run(-1,S), other=ids.slice(0,rows).map(i=>run(i,S));
  const U=[0],V=[0];
  let B=0,P=0;
  const results=[];
  for(const j of names){
    const guessed=new Set();
    P=Math.max(P,center.proof[j].length);
    for(const [row,o] of other.entries()){
      P=Math.max(P,o.proof[j].length);
      for(const [i,w,b] of o.proof[j])if(!b && w===S[i]){
        guessed.add(i);
        for(let alt=0;alt<4;alt++){
          const t=S.slice();t[i]=alt;
          const r=run(row,t);
          assert.deepEqual(r.live,o.live);assert.deepEqual(r.proof[j],o.proof[j]);stable++;
        }
      }
    }
    B=Math.max(B,guessed.size);
    let u=0,v=0;
    for(const [row,o] of other.entries()){
      if(o.live[j]===center.live[j])continue;
      const rise=o.live[j];
      if(rise){u++;rises++;}else{v++;falls++;}
      const terminals=(rise?o:center).proof[j].filter(([i,w,b])=>{
        if(w!==S[i])return false;
        if(rise)return !b && center.live[i] && !o.live[i];
        return i<rows ? b && i===row : !b && o.live[i] && !center.live[i];
      });
      assert(terminals.length);
      if(terminals.every(t=>t[3]!==j))nested++;
      if(rise)assert(terminals.every(t=>guessed.has(t[0])));
    }
    results.push({j,u,v});
  }
  for(let r=1;r<=levels;r++){
    const group=results.filter(a=>level(a.j)<=r);
    U.push(Math.max(...group.map(a=>a.u)));V.push(Math.max(...group.map(a=>a.v)));
    assert(U[r]<=B*(1+V[r-1]));
    assert(V[r]<=P*(1+U[r-1]));
  }
}
assert(rises && falls && nested && transfers && triggers && stable);
console.log({rises,falls,stable,nested});
