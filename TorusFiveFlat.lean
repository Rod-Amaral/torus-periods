import TorusFiveCopy

/-! Any valid width-125 table must have constant residue modulo five. -/
namespace Torus.Five.Profile
open Torus.Pencil Torus.Tree
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {z : ℕ → ℤ}

theorem inactive (ht : Valid T) (h : Critical 5 3 z)
    (copy : ∀ x : I, z x.val = ((T x).val:ℤ)) : ¬ Active (root 5 z) := by
  intro act
  obtain ⟨x,u,ne,eq⟩ := repeats (p:=5) (a:=2) (by decide) h
  have one := lock_pair h copy act x x rfl
  have two := lock_pair h copy act x u eq
  exact ne (separate125 ht one two (row_constant h copy act x) (row_constant h copy act u))

theorem flat125 (ht : Valid T) (x y : I) :
    ((T x).val:ℤ) ≡ (T y).val [ZMOD 5] := by
  obtain ⟨z,h,copy⟩ := realize_copy (by decide) ht
  have eq : root 5 z (x.val:K) = root 5 z (y.val:K) :=
    Classical.byContradiction fun ne => inactive ht h copy ⟨_,_,ne⟩
  have e (i : I) : ((T i).val:K) = root 5 z (i.val:K) := by
    rw [← Int.cast_natCast,← copy,← put_self 5 i.val,digit_div h.lip,put_cast]
    simp [show (5:K) = 0 by decide]
  change ((T x).val:ℤ) ≡ (T y).val [ZMOD ((5:ℕ):ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,e x,e y,eq]

#print axioms inactive
#print axioms flat125
end Torus.Five.Profile
