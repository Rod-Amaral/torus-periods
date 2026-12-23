import TorusFivePeakTilt
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

structure FitsSlots (p a b:ℕ) [Fact p.Prime] (z:ℕ→ℤ) : Prop where
  lip : Lip p z
  small : ∀ i, 0≤z i ∧ z i<(p:ℤ)^(a+b)
  bound : ∀ x<p^a, ∀ d≤b, ∀ r:ZMod p, (r≠0 ∨ d=b) → load a d r z x≤p^(a-1)

variable {b:ℕ}

theorem Feasible.slots (ha:0<a) (h:Feasible p a (a+b+1) z) :
    FitsSlots p a b (fun x => z x % ((p:ℤ)^(a+b))) := by
  let w (x:ℕ) := z x % ((p:ℤ)^(a+b))
  have pos : 0<(p:ℤ)^(a+b) := pow_pos (Int.natCast_pos.mpr (prime p).pos) _
  have low (x:ℕ) : w x ≡ z x [ZMOD (p:ℤ)^(a+b)] := Int.mod_modEq _ _
  have lip : Lip p w := by
    intro i x y d
    rcases le_total i (a+b) with e|e
    · exact (((low y).sub (low x)).of_dvd (pow_dvd_pow _ e)).dvd_iff.mpr (h.lip d)
    have g := (pow_dvd_pow (p:ℤ) e).trans (h.lip d)
    have eq : w x=w y := Int.modEq_iff_dvd.mpr g
    simp [eq]
  refine ⟨lip,fun x => ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩,?_⟩
  intro x hx d hd r hr
  have cmp : load a d r w x ≤ load a d r z x := by
    apply sum_le_sum
    intro y _
    apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    split
    next v =>
      rw [ite_eq_left]
      exact ⟨v.1,(((low y).sub (low x)).of_dvd (pow_dvd_pow _ (show j+1+d≤a+b by omega))).symm.trans v.2⟩
    exact Nat.zero_le _
  apply cmp.trans
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_sub_one]
  rcases hr with nr | rfl
  · exact load_any h.free hx nr
  exact top_limit h.free (by omega) hx r

theorem slot_lower (ha:0<a) (no : ¬∃ z, FitsSlots p a b z) :
    a+b+2≤heightIndex p a := by
  by_contra! e
  obtain ⟨z,h⟩ := (feasible_iff (p:=p) ha (by omega : a≤a+b+1)).mpr (by omega)
  exact no ⟨_,h.slots ha⟩

#print axioms slot_lower
end Torus.Pencil
