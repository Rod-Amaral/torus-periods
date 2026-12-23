import TorusFiveChordUpper
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {S:Finset (ZMod p)} {Q:ZMod p→Polynomial (ZMod p)} {u d:ℕ}

theorem Family.imbalance (h:Family S Q) (odd:2*m+1=p) (hp:2<p) (x:F) (hx:x∈S) :
    balance S Q m x + S.card≤2 := by
  have b (t:F) (ht:t∈S) : sign m (eval x (Q t))+1≤ if t=x then (2:ℤ) else 0 := by
    split
    · have := sign_range m (eval x (Q t));omega
    next ne=>rw [sign_ns hp odd _ (h.avoid t ht x hx ne)];decide
  have e:=sum_le_sum b
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq' _ x,ite_eq_left hx] at e
  exact e

theorem Family.lower (h:Family S Q) (odd:2*m+1=p) (hp:2<p) (big:4≤S.card) :
    (S.card:ℤ)*S.card^2≤4*(∑x:F,(balance S Q m x)^2) := by
  have b (x:F) (hx:x∈S) : (S.card:ℤ)^2 ≤ 4*(balance S Q m x)^2 := by
    have := h.imbalance odd hp x hx
    zify at big
    nlinarith
  have c := sum_le_sum b
  rw [sum_const,nsmul_eq_mul,←mul_sum] at c
  apply c.trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _=>sq_nonneg _)) (by decide)

#print axioms Family.lower
end
end Torus.Chord
