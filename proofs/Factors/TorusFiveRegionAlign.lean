import TorusFiveRegionMerge

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p}

theorem beam_at {x y : ℤ} {j : ℕ} (hj : j≤a) (dx : (2:ℤ)^j∣x)
    (nx : ¬(2:ℤ)^(j+1)∣x) (upper : k≤a) (lo : 0<k) (div : (2:ℤ)^(j+k)∣y)
    (nd : ¬(k<a ∧ (2:ℤ)^(j+(k+1))∣y)) :
    ∃ u, Beam a k u ∧ Agree (a+1+k) y (2^k*u*x) := by
  obtain ⟨z,hz⟩ := div
  have xx : Agree j 0 x := by simpa only [Agree,Int.modEq_iff_dvd,sub_zero] using dx
  have nn : ¬Agree (j+1) 0 x := by simpa only [Agree,Int.modEq_iff_dvd,sub_zero] using nx
  have dd : Agree j 0 (2^j*z) := by rw [Agree,Int.modEq_iff_dvd,sub_zero];exact dvd_mul_right _ _
  obtain ⟨u,e⟩ := solve_long (show j<a+1 by omega) xx nn dd
  have eq : Agree (a+1) (2^j*z) (u*x) := by
    simpa [Agree,Int.modEq_iff_dvd,dvd_sub_comm] using e
  refine ⟨u,⟨lo,upper,?_⟩,?_⟩
  · by_cases last : k=a
    · exact Or.inr last
    left
    intro even
    apply nd
    have v := (down eq (show j+1≤a+1 by omega)).dvd_iff.mpr (by
      rw [pow_succ']
      exact mul_dvd_mul even dx)
    refine ⟨by omega,?_⟩
    rw [hz,show j+(k+1)=k+(j+1) by omega,pow_add,pow_add (2:ℤ) j k,
      show 2^j*2^k*z=2^k*(2^j*z) by ring]
    exact mul_dvd_mul (dvd_refl _) v
  rw [hz,pow_add,mul_assoc (2^k) u x,show 2^j*2^k*z=2^k*(2^j*z) by ring]
  exact scale k eq


def Aligned (B : Board a p) (z : ZMod p) (b : ℤ) (F : ZMod p → Idx a p)
    (l k : ℕ) (R : Finset (ZMod p)) :=
  ∀ i∈B.band z b l R, ∀ j≤a, Agree j (B.x (F (B.X i))) (B.x i) →
    ¬Agree (j+1) (B.x (F (B.X i))) (B.x i) →
      Agree (j+k) (B.y (F (B.X i))) (B.y i)

theorem Column.aligned (f : Column B z b F) (odd : 2<p) (l : ℕ) (R) :
    Aligned B z b F l 1 R := by
  intro i hi j hj x _
  exact B.lip odd (f.x _) ((f.y _).trans (B.in_band.mp hi).1.symm) (by omega) x

theorem Column.same_x (f : Column B z b F) (odd : 2<p) (yi : B.Y i=z)
    (h : Agree (a+1) (B.x (F (B.X i))) (B.x i)) : F (B.X i)=i := by
  by_contra n
  apply B.separate odd n (f.x _) ((f.y _).trans yi.symm) 0
  rw [B.col_eq,zero_mul,zero_mul,sub_zero,sub_zero]
  exact h

theorem Aligned.filled (align : Aligned B z b F l k R) (d : Cluster B z b F l) (odd : 2<p)
    (sub : S⊆R) (many : 2<S.card) (sel : DigitGroup (B.y ∘ F) (l+k) v S) :
    Filled B z b l k S v := by
  refine ⟨many,?_⟩
  intro i hi
  obtain ⟨yi,bi,ri⟩ := B.in_band.mp hi
  refine (sel _ ri).trans ?_
  by_cases e : Agree (a+1) (B.x (F (B.X i))) (B.x i)
  · rw [Function.comp_apply,d.same_x odd yi e]
  obtain ⟨j,hj,x,n⟩ := first_diff e
  have le : l≤j := by
    by_contra! h
    exact n (down ((down (d.loc _) d.le).trans bi) h)
  exact down (align i (B.in_band.mpr ⟨yi,bi,sub ri⟩) j hj x n) (Nat.add_le_add_right le k)

#print axioms Aligned.filled
end Torus.Paired
