import TorusFiveNoPartner

/-! A constant prefix of three digits propagates across all matching two-digit prefixes. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {x : K} {a : ℤ}

theorem split_index (y : I) (h : (y.val:K)=x) : ∃ i k, y = index x i k := by
  refine ⟨(↑(y.val/5):K),(↑(y.val/25):K),?_⟩
  apply Fin.ext
  rw [← h]
  simp only [index,ZMod.val_natCast]
  have lt : y.val < 125 := y.isLt
  omega

theorem propagate125 (ht : Valid T) (h : same T 1 x a) (y : I)
    (low : ((T y).val:ℤ) ≡ a [ZMOD 25]) :
    ((T y).val:ℤ) ≡ a [ZMOD 125] := by
  by_cases e : (y.val:K) = x
  · obtain ⟨i,k,rfl⟩ := split_index y e
    exact h i k
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp low.symm
  by_cases z : (v:K) = 0
  · obtain ⟨q,hq⟩ := five_dvd _ z
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨q,by omega⟩)
  let G := sectionOf h (by decide)
  exfalso
  apply G.no_partner ht (y:=y) (v:=v)
  exact ⟨by change (y.val:K) ≠ rep x;rwa [cast_rep],z,
    show ((T y).val:ℤ) = a+25*v by omega⟩

#print axioms propagate125
end Torus.Five.Profile
