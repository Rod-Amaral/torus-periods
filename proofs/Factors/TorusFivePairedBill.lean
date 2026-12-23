import TorusFivePairedRigid

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

noncomputable def tick (a : ℕ) (P Q D : Point) : ℕ :=
  if OnRay (W a) (H a) P Q D then 1 else 0

noncomputable def bill (a : ℕ) (P Q : Point) : ℕ :=
  (∑ l ∈ range a, ∑ t ∈ units 2 (a+1), tick a P Q (t.val,(2:ℤ)^(l+1))) +
    ∑ t ∈ nonunits 2 (a+1), tick a P Q (1,(2:ℤ)^a*t.val)

theorem bill_ge {P Q : Point} (hi : k≤a) (h : close 2 k (Q.1-P.1) (Q.2-P.2)) :
    2^k ≤ bill a P Q := by
  let i : Ix 2 (a+1) := ⟨0,by positivity⟩
  let j : Ix 2 (a+1) := ⟨1,by
    have := Nat.two_pow_pos (a+1)
    omega⟩
  have n : i≠j := by intro e;have := congrArg Fin.val e;exact Nat.zero_ne_one this
  let f (m : Ix 2 (a+1)) := if m=i then P else Q
  have hsel : j ∈ selected 2 (a+1) k f i := by
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [f,Ne.symm n,↓reduceIte] using h⟩
  have d := degree_ge Nat.prime_two (show k<a+1 by omega) a hsel
  simpa only [degree,mark,and_iff_right n,Nat.cast_ofNat,f,Ne.symm n,↓reduceIte,bill,tick,H,W] using d

theorem bill_same {P Q : Point} (hi : k≤a) (x : Agree (a+1) P.1 Q.1)
    (y : Agree (a+1+k) P.2 Q.2) : k*2^a ≤ bill a P Q := by
  refine le_trans ?_ (Nat.le_add_right _ _)
  have ss := range_mono hi
  refine le_trans ?_ (sum_le_sum_of_subset ss)
  have hu := (sizes Nat.prime_two (show 0<a+1 by omega)).1
  rw [Nat.add_sub_cancel,show 2^(a+1)-2^a=2^a by rw [pow_succ];omega] at hu
  have e : k*2^a = ∑ _l ∈ range k,∑ _t∈units 2 (a+1), (1:ℕ) := by simp [hu]
  rw [e]
  apply sum_le_sum
  intro l hl
  have le := mem_range.mp hl
  apply sum_le_sum
  intro t _
  unfold tick
  rw [ite_eq_left]
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp (down y (show a+1+(l+1)≤a+1+k by omega))
  refine ⟨2^(a+1)*v,?_,?_⟩
  · apply Int.modEq_iff_dvd.mpr
    simp only [W,Nat.cast_pow,Nat.cast_ofNat]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (Int.modEq_iff_dvd.mp x)
  rw [hv,pow_add]
  ring_nf
  rfl

#print axioms bill_same
end Torus.Paired
