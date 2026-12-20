import TorusFiveAngle
import TorusFiveOuterBound

/-! A pair of rows with the same third digit cannot use a slope
    present in the other block. -/
namespace Torus.Five.Profile.Stable
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {G H : Band T 0} (P : Stable G) {i j c : K}

theorem avoids (ht : Valid T) (diff : (H.t:K) ≠ G.t) (same : H.a=G.a)
    (ij : i ≠ j) (hi : G.A i=c) (hj : G.A j=c) (r : K) :
    sec P.B i j ≠ (H.A r-c)/((H.t:K)-G.t) := by
  intro eq
  let s := sec P.B i j
  have sn : s ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (P.different ht ij.symm (hj.trans hi.symm))) (sub_ne_zero.mpr ij.symm)
  let y := H.idx r 0
  have p : (y.val:K)=(H.t:K) := by
    unfold y
    rw [← Int.cast_natCast,H.loc]
    simp [show (5:K) = 0 by decide]
  have yt : (y.val:K) ≠ G.t := by rwa [p]
  let v := H.Z r 0-rep c
  have hy : ((T y).val:ℤ)=G.a+25*(rep c+v) := by
    unfold y v
    rw [H.code,same]
    ring
  have e : (v:K)=s*((y.val:K)-G.t) := by
    unfold v s
    rw [p,eq,div_mul_cancel₀ _ (sub_ne_zero.mpr diff),Int.cast_sub,cast_rep]
    rfl
  let z := P.B i-s*i
  obtain ⟨S,ub,yes⟩ := G.outer_bound ht yt hy sn e z
  have member (u k : K) (h : G.A u=c) (m : P.B u=s*u+z) : G.idx u k ∈ S :=
    yes u k (P.restZ u k) (by rw [P.split,h]) (by rw [P.cast_restZ,m])
  have hj' : P.B j=s*j+z := by
    have q : s*(j-i) = P.B j-P.B i := div_mul_cancel₀ _ (sub_ne_zero.mpr ij.symm)
    unfold z
    linear_combination -q
  have incl : insert (G.idx j 0) (univ.image (G.idx i)) ⊆ S := by
    apply insert_subset (member j 0 hj hj')
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact member i k hi (by unfold z;ring)
  have no : G.idx j 0 ∉ univ.image (G.idx i) := by
    intro h
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact G.disjoint ij hk
  have lt := (card_le_card incl).trans ub
  rw [card_insert_of_notMem no,card_image_of_injective _ (G.inj i),card_univ,ZMod.card] at lt
  omega

#print axioms avoids
end Torus.Five.Profile.Stable
