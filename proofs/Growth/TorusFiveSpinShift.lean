import TorusFiveSpinMetric
namespace Torus.Mirror
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ}
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

def shift (z x:F) := x+z
def cost (S:Finset F) (z:F) := loss S (shift z)

theorem shift_inj (z:F) : Function.Injective (shift z) :=
  fun _ _ g=>add_right_cancel g

theorem cost_add (S:Finset F) (x y:F) : cost S (x+y)≤cost S x+cost S y :=
  triangle S (shift_inj x) (by intro a;unfold shift;ring)

theorem cost_back (S:Finset F) (x y:F) : cost S x≤cost S y+cost S (x+y) :=
  compare S (shift_inj y) (by intro a;unfold shift;ring)

theorem cost_zero (S:Finset F) : cost S 0=0 := by
  simp [cost,loss,miss,shift]

variable [Fact p.Prime]
theorem climb (S:Finset F) (ne:z≠0) (bound:cost S z≤e) (reach:k≤cost S y) :
    ∃x:F,k≤cost S x ∧ cost S x≤k+e := by
  have step (i:ℕ) (u:k≤cost S (i • z)) :
      ∃x:F,k≤cost S x ∧ cost S x≤k+e := by
    induction i with
    | zero=>
      rw [zero_smul,cost_zero] at u
      exact ⟨0,by rwa [cost_zero],by rw [cost_zero];omega⟩
    | succ i ih=>
      by_cases h:k≤cost S (i • z)
      · exact ih h
      refine ⟨_,u,?_⟩
      rw [succ_nsmul]
      exact (cost_add S _ _).trans (Nat.add_le_add (by omega) bound)
  apply step (y/z).val
  rwa [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ ne]

#print axioms climb
end
end Torus.Mirror
