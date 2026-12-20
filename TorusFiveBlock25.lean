import TorusFiveNoActive

/-! Any candidate at width 125 has a whole block with constant output modulo 25. -/
namespace Torus.Five.Profile
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

theorem Board.constant_block (P : Board T) (ht : Valid T) :
    ∃ x b : K, ∀ i, P.F x i=b := by
  by_contra! h
  apply P.no_allActive ht
  intro x
  obtain ⟨i,hi⟩ := h x (P.F x 0)
  exact ⟨i,0,hi⟩

theorem Board.low (P : Board T) {x b : K} (h : ∀ i, P.F x i=b) :
    same T 0 x (rep P.a+5*rep b) := by
  intro i k
  rw [P.code,h i]
  exact Int.modEq_iff_dvd.mpr ⟨-P.Z x i k,by ring⟩

theorem block25 (ht : Valid T) : ∃ x : K, ∃ a : ℤ,
    ∀ i k, ((T (index x i k)).val:ℤ) ≡ a [ZMOD 25] := by
  obtain ⟨P⟩ := Board.exists_board ht
  obtain ⟨x,b,h⟩ := P.constant_block ht
  exact ⟨x,_,P.low h⟩

#print axioms block25
end Torus.Five.Profile
