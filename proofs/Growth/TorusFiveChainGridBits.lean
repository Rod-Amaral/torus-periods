import TorusFiveChainGridKeep
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

def lit (u:ℕ) := (Finset.range 8).filter (fun j=>u.testBit (2*j)=true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem eights (u:ℕ) :
    (u &&& 4369)%15 =
      (if u.testBit 0 then 1 else 0)+(if u.testBit 4 then 1 else 0)+
      (if u.testBit 8 then 1 else 0)+(if u.testBit 12 then 1 else 0):=by
  have E:∀i:Fin 4370, i.val &&& 4369=i.val→
    i.val%15=(if i.val.testBit 0 then 1 else 0)+(if i.val.testBit 4 then 1 else 0)+
      (if i.val.testBit 8 then 1 else 0)+(if i.val.testBit 12 then 1 else 0):=by decide +kernel
  have h:=E ⟨_,Nat.lt_succ_of_le (Nat.and_le_right (n:=u) (m:=4369))⟩
    (by dsimp only;rw [Nat.and_assoc,Nat.and_self])
  dsimp only at h
  simp only [Nat.testBit_and,show Nat.testBit 4369 0=true by decide,
    show Nat.testBit 4369 4=true by decide,show Nat.testBit 4369 8=true by decide,
    show Nat.testBit 4369 12=true by decide,Bool.and_true] at h
  exact h

theorem compact_eq (u:ℕ) : compact u=(lit u).card:=by
  have x:=eights u
  have y:=eights (u >>> 2)
  simp only [Nat.testBit_shiftRight,Nat.reduceAdd] at y
  have one (j:ℕ) : (if u.testBit j then 1 else 0)≤1:=by split <;> decide
  have a0:=one 0
  have a1:=one 2
  have a2:=one 4
  have a3:=one 6
  have a4:=one 8
  have a5:=one 10
  have a6:=one 12
  have a7:=one 14
  have h:(u &&& 4369)%15≤4 ∧ ((u>>>2) &&& 4369)%15≤4:=by rw [x,y];constructor <;> omega
  unfold compact lit
  rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega: (u &&& 4369)%15+((u>>>2) &&& 4369)%15<15),x,y]
  simp only [Finset.card_filter,Finset.sum_range_succ,Finset.sum_range_zero,
    Nat.reduceMul, Nat.zero_add]
  omega

#print axioms compact_eq

end Torus.Chain
