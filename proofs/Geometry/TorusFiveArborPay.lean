import TorusFiveArborShow
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def cost4 (n x y:ℕ):ℕ:=
   let a:=min x y/3
   let b:=max x y/3
   if n=1 then
     if b=3 then if 2≤a then 6 else 12
     else if b=2 then if a=2 then 9 else 15
     else if a=1 then 18 else 21
   else if n=2 then
     if b=3 then if a=3 then 0 else if a=2 then 6 else 9
     else if b=2 then if a=2 then 9 else if a=1 then 15 else 18
     else 18
   else if x=0 ∧ y=0 ∨ x=9 ∧ y=0 ∨ x=0 ∧ y=9 ∨ x=4 ∧ y=9 ∨ x=9 ∧ y=4 then 23-(x+y) else 24-(x+y)

def pay4 (s:Vec) (n:ℕ):Prop :=
  extraDeck s.1≠[] ∧ extraDeck s.2.1≠[] ∧ extraDeck s.2.2≠[] ∧
  ∀a∈extraDeck s.1,∀b∈extraDeck s.2.1,∀c∈extraDeck s.2.2,∀x y:Fin 10,
    let f:=cost4 n x y
    0<f → ¬fitsRow (trio a b c) x y (f-1) id
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

instance (s:Vec) (n:ℕ):Decidable (pay4 s n):=by unfold pay4;infer_instance
theorem fee4 : ∀n∈[1,2,4],∀s∈category n,pay4 s n:=by decide +kernel

#print axioms fee4

end Torus.Pencil.Fuse.Arbor
