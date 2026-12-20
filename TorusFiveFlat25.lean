import TorusFiveMarked
import TorusFiveNoFour

/-! Any candidate table at width 125 has constant output modulo 25.
    Its third digit varies separately in all five blocks. -/
namespace Torus.Five.Profile
open Torus.Pencil
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

theorem flat25 (ht : Valid T) : ∃ a : ℤ, ∀ y, ((T y).val:ℤ) ≡ a [ZMOD 25] := by
  obtain ⟨P⟩ := Board.exists_board ht
  obtain ⟨x,b,f⟩ := P.constant_block ht
  refine ⟨rep P.a+5*rep b,fun y => ?_⟩
  let z := (y.val:K)
  obtain ⟨i,k,e⟩ := split_index (x:=z) y rfl
  rw [e]
  exact P.low (P.all_solid ht f z) i k

theorem final_case (ht : Valid T) :
    ∃ a : ℤ, (∀ y, ((T y).val:ℤ) ≡ a [ZMOD 25]) ∧
      (∀ x : K, ∀ c : ℤ, ∃ i k, ¬ ((T (index x i k)).val:ℤ) ≡ c [ZMOD 125]) ∧
      ∃ x, ¬ (prefixLayer T a).Double x := by
  obtain ⟨a,h⟩ := flat25 ht
  exact ⟨a,h,every125 ht,sparse125 ht a⟩

theorem reduce_flat (h : ∀ T : Data, Valid T →
    ∀ a : ℤ, (∀ y, ((T y).val:ℤ) ≡ a [ZMOD 25]) → ∀ i, (prefixLayer T a).Double i) :
    exactFormula 125 = 390625 := by
  apply reduction125
  intro T ht
  obtain ⟨a,p⟩ := flat25 ht
  exact ⟨a,h T ht a p⟩

#print axioms flat25
#print axioms final_case
#print axioms reduce_flat
end Torus.Five.Profile
