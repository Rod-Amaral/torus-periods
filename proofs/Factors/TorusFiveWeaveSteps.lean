import TorusFiveWeaveShape
import TorusFivePowerStep
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

theorem Pad.realize (ha:0<a) (odd:2<p) (ne:p≠5) :
    ∃ z, Feasible p (a+2) (heightIndex p a+5) z ∧ ∀ i:F, DistinctRows p a (child z i) := by
  obtain ⟨C⟩ := head odd ne
  obtain ⟨w,h⟩ := attained p ha
  have le := index_le p ha
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero (show heightIndex p a≠0 by omega)
  rw [e] at h le ⊢
  rw [show b.succ+5=5+b+1 by omega]
  exact ⟨_,prepend C w h le,shape C w h.lip a⟩

theorem two_step (ha:0<a) (odd:2<p) (ne:p≠5) :
    heightIndex p (a+2) ≤ heightIndex p a+5 := by
  have := index_le p ha
  obtain ⟨z,h,_⟩ := Pad.realize ha odd ne
  exact (feasible_iff (by omega : 0<a+2) (by omega : a+2≤heightIndex p a+5)).mp ⟨z,h⟩

theorem pair_threshold (ha:1<a) (odd:2<p) (ne:p≠5) (i:F) (n:ℕ) :
    (∃ z, Feasible p (a+2) n z ∧ DistinctRows p a (child z i)) ↔
      heightIndex p a+5 ≤ n := by
  constructor
  · rintro ⟨z,h,d⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    exact d.cost (by omega) h odd
  intro le
  obtain ⟨z,h,d⟩ := Pad.realize (by omega : 0<a) odd ne
  exact ⟨z,h.raise_height le,d i⟩

theorem no_pair (ha:1<a) (odd:2<p)
    (h : Feasible p (a+2) n z) (low : n<heightIndex p a+5) (i:F) :
    ¬DistinctRows p a (child z i) := by
  intro d
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
  exact low.not_ge (d.cost (by omega) h odd)

omit [Fact p.Prime] in
theorem period_two_step (hp:p.Prime) (ha:0<a) (odd:2<p) (ne:p≠5) :
    exactFormula (p^(a+2)) ∣ exactFormula (p^a)*p^5 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [power_index hp (by omega : 0<a+2),power_index hp ha,←pow_add]
  exact pow_dvd_pow _ (two_step ha odd ne)

#print axioms Pad.realize
#print axioms pair_threshold
#print axioms no_pair
#print axioms period_two_step
end Torus.Pencil
