import TorusFivePairedBudget
import TorusFivePairedLayer

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u : ℤ} {S T : Finset (ZMod p)}

theorem Fork.cost (d : Fork B z b l u S T) (odd : 2<p) (f : Column B z b F)
    {r s : ZMod p} (h : Agree (a+1) (B.y (F r)) (B.y (F s))) :
    (a+1-l)*2^a ≤ ∑ j∈B.around z l b s, bill a (B.f (F r)) (B.f j) := by
  let U := B.around z l b s
  let active (j) (m) := Agree m b (B.x j) ∧ ¬Agree (m+1) b (B.x j)
  have one (j) (hj : j∈U) :
      (∑ m∈Icc l a, if active j m then 2^m else 0) ≤ bill a (B.f (F r)) (B.f j) := by
    by_cases has : ∃ m∈Icc l a, active j m
    · obtain ⟨m,hm,x,nx⟩ := has
      rw [sum_eq_single_of_mem m hm]
      · rw [ite_eq_left ⟨x,nx⟩]
        obtain ⟨_,hi⟩ := mem_Icc.mp hm
        obtain ⟨sj,yj,_,_⟩ := (mem_filter.mp hj).2
        have ly := B.lip odd ((f.x s).trans sj.symm) ((f.y s).trans yj.symm)
          (show m<a+1 by omega) ((down (f.loc s) (by omega)).trans x)
        have y := (down h (show m+1≤a+1 by omega)).trans ly
        apply bill_ge hi
        refine ⟨Int.modEq_iff_dvd.mp ((down (f.loc r) (by omega)).trans x),?_,
          Int.modEq_iff_dvd.mp y⟩
        intro e
        exact nx ((down (f.loc r) (by omega)).symm.trans (Int.modEq_iff_dvd.mpr e))
      intro n _ nm
      split
      next h' =>
        rcases lt_or_gt_of_ne nm with lt|lt
        · exact (h'.2 (down x lt)).elim
        · exact (nx (down h'.1 lt)).elim
      rfl
    rw [sum_eq_zero (fun m hm => ite_eq_right (fun e => has ⟨m,hm,e⟩))]
    exact Nat.zero_le _
  refine le_trans ?_ (sum_le_sum one)
  rw [sum_comm]
  have e : (a+1-l)*2^a=∑ _m∈Icc l a,2^a := by simp
  rw [e]
  apply sum_le_sum
  intro m hm
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  rw [←sum_filter,sum_const,smul_eq_mul]
  exact d.layer odd s lo hi

theorem Fork.repeated (d : Fork B z b l u S T) (odd : 2<p) (f : Column B z b F)
    {r : ZMod p} {j} (hj : j∈B.around z l b r) : B.map j=B.map (F r) := by
  obtain ⟨xj,yj,bj,_⟩ := (mem_filter.mp hj).2
  obtain ⟨G,g,e⟩ := B.column odd j
  rw [yj] at g
  rw [xj] at e
  have eq := d.rigid odd bj (by rfl) g f r
  rw [e] at eq
  exact Prod.ext (xj.trans (f.x r).symm) eq

#print axioms Fork.cost
end Torus.Paired
