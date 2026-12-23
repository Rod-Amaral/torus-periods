import TorusFiveArborGainCross
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

def possible (f:T→T→ℕ) (g:T→T) (r:T) (X:ℕ):Prop:=
  ∀i:T,(∀v:T,0<f i v → charge f i v r≤X) ∧
    X%(if f i (g i)=5 then 3 else 9)=charge f i (g i) r%(if f i (g i)=5 then 3 else 9)

def agree (f:T→T→ℕ) (g:T→T) (r:T):Prop:=
  ∀i:T,charge f i (g i) r%3=charge f 0 (g 0) r%3

def blocked (f:T→T→ℕ) (g:T→T):Prop:=
  agree f g 1 → agree f g 2 →
  ∀X:Fin 10,possible f g 1 X → ∀Y:Fin 10,possible f g 2 Y →
    f 0 (g 0)=5 ∧ X.val=charge f 0 (g 0) 1+3 ∧ Y.val=charge f 0 (g 0) 2+3

set_option synthInstance.maxSize 5000 in
instance blockDec (f:T→T→ℕ) (g:T→T):Decidable (blocked f g):=by
  unfold blocked agree possible
  infer_instance

abbrev Choice := Fin 3 × Bool × ZMod 3

def shape (x:Choice) (c:T):ℕ:=
  if c=x.2.2 then (if x.1=0 then 6 else if x.1=1 then 4 else 5)
  else if c=(if x.2.1 then x.2.2+1 else x.2.2-1) then (if x.1=0 then 3 else 4)
  else (if x.1=1 then 1 else 0)

def test3 (x y z:Choice):Prop:=
  let V:=fun i:T=>if i=0 then x else if i=1 then y else z
  blocked (fun i=>shape (V i)) (fun i=>(V i).2.2)

instance (x y z:Choice):Decidable (test3 x y z):=by unfold test3;infer_instance

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
theorem testAll : ∀x y z:Choice,test3 x y z:=by decide

#print axioms testAll

end Torus.Pencil.Trio.Gain
