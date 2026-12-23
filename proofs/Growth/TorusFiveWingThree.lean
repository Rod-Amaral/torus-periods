import TorusFiveWingExtended
import TorusFiveWingTested
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def sameDigit (a b k l x y w:ℕ):Prop :=
  deck a≠[] ∧ deck b≠[] ∧ ∀r∈deck a,∀s∈deck b,∀t∈deck b,
    let M:=trio r s t
    payable M x y w ∨ payable M y x w → ∃u:K,M 0 u=k ∧ M 1 u=l ∧ M 2 u=l

def noFinal (k l x y w:ℕ):Prop :=
   let a:=lastDeck k (slot x) (slot y)
   let b:=lastDeck l (slot x) (slot y)
   a≠[] ∧ b≠[] ∧ ∀r∈a,∀s∈b,∀t∈b,¬settlement (trio r s t) w

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
instance (a b k l x y w:ℕ):Decidable (sameDigit a b k l x y w):=by unfold sameDigit;infer_instance
instance (k l x y w:ℕ):Decidable (noFinal k l x y w):=by unfold noFinal;infer_instance

theorem same18 : sameDigit 18 1793 1 112 5 9 4:=by decide +kernel
theorem same46 : sameDigit 1952 1952 122 122 0 5 5:=by decide +kernel
theorem same49 : sameDigit 1792 1952 112 122 0 6 5:=by decide +kernel

theorem final18 : noFinal 1 112 5 9 4:=by decide +kernel
theorem final46 : noFinal 122 122 0 5 5:=by decide +kernel
theorem final49 : noFinal 112 122 0 6 5:=by decide +kernel

#print axioms final18
#print axioms final46
#print axioms final49

end Torus.Pencil.Fuse.Wing
