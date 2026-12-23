import TorusFivePairedBill

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

omit [Fact p.Prime] in
theorem Board.budget (B : Board a p) (i : Idx a p) (U : Finset (Idx a p))
    (lim : ∀ D, ∀ j∈U, ∀ l∈U, j∈B.on (B.f i) D → l∈B.on (B.f i) D → j=l) :
    (∑ j∈U, bill a (B.f i) (B.f j)) ≤ (a+1)*2^a := by
  have one (D : Point) : ∑ j∈U, tick a (B.f i) (B.f j) D ≤ 1 := by
    unfold tick
    rw [← card_filter]
    apply card_le_one.mpr
    intro j hj l hl
    obtain ⟨uj,xj⟩ := mem_filter.mp hj
    obtain ⟨ul,xl⟩ := mem_filter.mp hl
    exact lim D j uj l ul (mem_filter.mpr ⟨mem_univ _,xj⟩) (mem_filter.mpr ⟨mem_univ _,xl⟩)
  obtain ⟨hu,hn⟩ := sizes Nat.prime_two (show 0<a+1 by omega)
  rw [Nat.add_sub_cancel,show 2^(a+1)-2^a=2^a by rw [pow_succ];omega] at hu
  rw [Nat.add_sub_cancel] at hn
  have e : (a+1)*2^a = (∑ _l ∈ range a,∑ _t∈units 2 (a+1), (1:ℕ)) +
      ∑ _t∈nonunits 2 (a+1), (1:ℕ) := by simp [hu,hn,Nat.succ_mul]
  unfold bill
  rw [sum_add_distrib,e]
  apply Nat.add_le_add
  · rw [sum_comm]
    apply sum_le_sum
    intro j _
    rw [sum_comm]
    exact sum_le_sum fun t _ => one _
  rw [sum_comm]
  exact sum_le_sum fun t _ => one _

theorem Board.collision_budget (B : Board a p) (odd : 2<p) (i : Idx a p) (U : Finset (Idx a p))
    (avoid : i∉U) (y : ∀ j∈U, B.Y j=B.Y i)
    (w : XY p) (m : ∀ j∈U, B.map j=B.map i ∨ B.map j=w) :
    (∑ j∈U, bill a (B.f i) (B.f j)) ≤ (a+1)*2^a := by
  apply B.budget
  intro D j uj l ul lj ll
  by_contra jl
  have oi : i ∈ B.on (B.f i) D := mem_filter.mpr ⟨mem_univ _,0,by simp,by simp⟩
  apply B.det odd oi lj ll (y j uj) (y l ul) (by rintro rfl;contradiction)
    (by rintro rfl;contradiction) jl
  rcases m j uj with ej|ej <;> rcases m l ul with el|el <;> rw [ej,el] <;> simp [Torus.det]
  ring

#print axioms Board.collision_budget
end Torus.Paired
