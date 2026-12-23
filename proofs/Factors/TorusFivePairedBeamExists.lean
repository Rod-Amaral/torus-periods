import TorusFivePairedAdvance

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

theorem first_diff {x y : ℤ} (h : ¬Agree (a+1) x y) :
    ∃ j≤a, Agree j x y ∧ ¬Agree (j+1) x y := by
  induction a with
  | zero => exact ⟨0,le_rfl,by rw [Agree,pow_zero];exact Int.modEq_one,h⟩
  | succ a ih =>
    by_cases q : Agree (a+1) x y
    · exact ⟨a+1,le_rfl,q,h⟩
    obtain ⟨j,hj,e,n⟩ := ih q
    exact ⟨j,by omega,e,n⟩

theorem beam_exists {x y : ℤ} {j : ℕ} (pos : 1≤a) (hj : j≤a)
    (dx : (2:ℤ)^j∣x) (nx : ¬(2:ℤ)^(j+1)∣x) (dy : (2:ℤ)^(j+1)∣y) :
    ∃ k u, Beam a k u ∧ Agree (a+1+k) y (2^k*u*x) := by
  have pick : ∃ k, k≤a ∧ 0<k ∧ (2:ℤ)^(j+k)∣y ∧ ¬(k<a ∧ (2:ℤ)^(j+(k+1))∣y) := by
    let V := (Icc 1 a).filter fun k => (2:ℤ)^(j+k)∣y
    have ne : V.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,pos⟩,dy⟩⟩
    let k := V.max' ne
    obtain ⟨le,div⟩ := mem_filter.mp (max'_mem V ne)
    obtain ⟨lo,hi⟩ := mem_Icc.mp le
    refine ⟨k,hi,lo,div,?_⟩
    rintro ⟨lt,d⟩
    have e : k+1≤k := le_max' V _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,lt⟩,d⟩)
    omega
  obtain ⟨k,upper,lo,div,nd⟩ := pick
  obtain ⟨z,hz⟩ := div
  have xx : Agree j 0 x := by simpa only [Agree,Int.modEq_iff_dvd,sub_zero] using dx
  have nn : ¬Agree (j+1) 0 x := by simpa only [Agree,Int.modEq_iff_dvd,sub_zero] using nx
  have dd : Agree j 0 (2^j*z) := by rw [Agree,Int.modEq_iff_dvd,sub_zero];exact dvd_mul_right _ _
  obtain ⟨u,e⟩ := solve_long (show j<a+1 by omega) xx nn dd
  have eq : Agree (a+1) (2^j*z) (u*x) := by
    simpa [Agree,Int.modEq_iff_dvd,dvd_sub_comm] using e
  refine ⟨k,u,⟨lo,upper,?_⟩,?_⟩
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

#print axioms beam_exists
end Torus.Paired
