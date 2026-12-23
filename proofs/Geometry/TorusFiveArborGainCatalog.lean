import TorusFiveArborGainBase
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

def freq3 (M R:T→T) (c:T):ℕ:=
  weight (M 0) (R 0) c+weight (M 1) (R 1) c+weight (M 2) (R 2) c

def Census (f:T→ℕ) (c:T) (a d b:ℕ):Prop:=
  f c=a ∧ ((f (c+1)=d ∧ f (c-1)=b) ∨ (f (c+1)=b ∧ f (c-1)=d))

def excess (M R:T→T) (i j k:T):Prop:=
  openRay M R i ∧ core M R i 1+core M R i 2+2 <
    ray M R j (R j) 1+ray M R k (R k) 2

def six (M R:T→T) (c:T):Prop:=
  Census (freq3 M R) c 6 3 0 ∧ ∀i:T,M i=c ∧ rich M R i

def four (M R:T→T) (i:T):Prop:=
  Census (freq3 M R) (M i) 4 4 1 ∧ rich M R i ∧ R (i+1)=M i ∧ R (i-1)=M i

def five (M R:T→T) (i:T):Prop:=
  Census (freq3 M R) (M i) 5 4 0 ∧ pair M R i

def classify (M R:T→T):Prop:=
  (∀i:T,M i≠R i) →
  (∀i:T,core M R i 1≤3 ∧ core M R i 2≤3 ∧ ray M R i (R i) 1≤3 ∧ ray M R i (R i) 2≤3) →
  (∃i j k:T,excess M R i j k) ∨
    (∃c:T,six M R c) ∨ (∃i:T,four M R i) ∨ ∃i:T,five M R i

set_option synthInstance.maxSize 8000 in
instance classDec (M R:T→T): Decidable (classify M R):=by
  unfold classify excess six four five Census rich pair openRay bigger
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem finiteRows : ∀u v w a b c:T, classify (triple u v w) (triple a b c):=by decide

theorem catalog (L:Label z) (H:Slim b z):
    let M:=frequent L
    let R:=single L
    (∃i j k:T,excess M R i j k) ∨
      (∃c:T,six M R c) ∨ (∃i:T,four M R i) ∨ ∃i:T,five M R i:=by
  have P:=finiteRows (frequent L 0) (frequent L 1) (frequent L 2)
    (single L 0) (single L 1) (single L 2)
  rw [recode,recode] at P
  exact P L.rare (fun i=>⟨maximum L H.good H.flat i (L.A i) (by decide),
    maximum L H.good H.flat i (L.A i) (by decide),maximum L H.good H.flat i (L.C i) (by decide),
    maximum L H.good H.flat i (L.C i) (by decide)⟩)

#print axioms catalog

end Torus.Pencil.Trio.Gain
