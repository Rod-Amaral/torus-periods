import TorusFiveHigher

/-! Three whole rows with equal third digit give a triangle on the fourth digit. -/
namespace Torus.Five.Profile.Stable
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {G : Band T 0} (P : Stable G) {i j k : K}

theorem angle (ht : Valid T)
    (a : G.A j=G.A i) (b' : G.A k=G.A i)
    (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k) : sec P.B i j ≠ sec P.B i k := by
  intro e
  let s := sec P.B i j
  let b := P.B i-s*i
  have through (r : K) (ri : r ≠ i) (p : sec P.B i r=s) : P.B r = s*r+b := by
    have q : s*(r-i) = P.B r-P.B i := by rw [← p,sec,div_mul_cancel₀ _ (sub_ne_zero.mpr ri)]
    unfold b
    linear_combination -q
  have sn : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr (P.different ht ji a)) (sub_ne_zero.mpr ji)
  let V := G.internal (G.A i) s b
  let m := fun r => (V.col r).card
  have p : 5 ≤ m i := P.internal_size rfl (by unfold b;ring)
  have c : 5 ≤ m j := P.internal_size a (through _ ji rfl)
  have d : 5 ≤ m k := P.internal_size b' (through _ ki e.symm)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<5) p)
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<5) c)
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  have rules : Rules m := V.rules ht (Or.inl ⟨show 0<1 by decide,fun h => sn ((ZMod.natCast_zmod_val s).symm.trans
    ((ZMod.natCast_eq_zero_iff _ _).mpr h))⟩) hx hy
    (by rw [ex,ey];exact ji.symm)

  have := rules.three i j k ji.symm ki.symm jk (by omega) (by omega) (by omega)
  omega

#print axioms angle
end Torus.Five.Profile.Stable
