import TorusFiveWingBudget
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def shapes (M:Map') (x y:ℕ) (u j:K) := next M x y j u

theorem summary (cap:FitsSlots 3 4 4 z) (h i:K) (p:ℤ) (u:K)
    (V:ActiveAt z h i (addDigit p 1 u) 2):
    let R:=shapes (arr z h i p 1) (left z h i p 1 1) (left z h i p 1 2) u
    let q:=addDigit p 1 u
    outside z h i q 2 0+9*Demand R (left z h i q 2 1) (left z h i q 2 2)≤135:=by
  intro R q
  obtain ⟨S,P⟩:=pack cap h i q (by decide:1≤4)
  have T:=four_digits cap P V
  have E:Refines R S:=by
    intro j
    have B:arr z h i p 1 j u≤3:=(card_le_univ _).trans (ZMod.card 3).le
    obtain ⟨a,A,D⟩:=P j
    refine ⟨small _ _ B,P.rows j,?_⟩
    rw [D]
    exact Envelope.picks _ _ _ (priced (d:=1) (p:=p) cap (by decide) A) B
  have X:left z h i q 2 1≤3:=by unfold left;omega
  have Y:left z h i q 2 2≤3:=by unfold left;omega
  have U:=(decrease E X Y).2
  omega

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 5000
theorem balance : ∀a b c:Type6,∀x y z:Fin 4,x.val≤y.val→
    later a b c y z ≤ later a b c x z ∧ later a b c z y ≤ later a b c z x:=by decide +kernel

theorem relax {R:K→ℕ} (H:∀j,R j≤5) {s t:ℕ} (X:x≤s) (Y:y≤t) (S:s≤3) (T:t≤3) :
    Demand R s t≤Demand R x y:=by
  let A (j:K):Type6:=⟨R j,Nat.lt_succ_iff.mpr (H j)⟩
  have B:=balance (A 0) (A 1) (A 2)
  exact (B ⟨x,by omega⟩ ⟨s,by omega⟩ ⟨t,by omega⟩ X).1.trans
    (B ⟨y,by omega⟩ ⟨t,by omega⟩ ⟨x,by omega⟩ Y).2

#print axioms summary
#print axioms relax

end Torus.Pencil.Fuse.Wing
