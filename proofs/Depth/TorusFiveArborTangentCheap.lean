import TorusFiveArborTangentPrice
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section
open Torus.Chain.Canopy.Last Torus.Pencil Torus.Square
variable {G : ℕ → ZMod p → ZMod p} {u v : ℕ} {r b : ZMod p}
variable {z : ℕ → ℤ} {d : ℕ} {w : ℕ × ZMod p}
variable {W : Finset (ℕ × ZMod p)}

omit [Fact p.Prime] in
theorem enough (P : 4<p) (V : 2≤k) (U' : k≤s) (S : s≤p) (R : k<p)
    (Q : (j:ℚ) + credit p (s:ℚ) ≤ credit p (k:ℚ))
    (W : p ≤ j+k) (E : k=2 → p ≤ j+1) : False := by
  have P' : (4:ℚ) < p := by exact_mod_cast P
  have V' : (2:ℚ) ≤ k := by exact_mod_cast V
  have K : (k:ℚ) ≤ s := by exact_mod_cast U'
  have S' : (s:ℚ) ≤ p := by exact_mod_cast S
  have R' : (k:ℚ) < p := by exact_mod_cast R
  have A : (j:ℚ)+(p:ℚ)/(p-1:ℚ) ≤ (p:ℚ)/(k-1:ℚ) := by
    refine le_trans (add_le_add_right ?_ _) Q
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by linarith : 0 < (s:ℚ)-1) (by linarith)
  have L : (1:ℚ)<(p:ℚ)/(p-1:ℚ) :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith)
  by_cases Z : k=2
  · have H : (p:ℚ) ≤ (j:ℚ)+1 := by exact_mod_cast E Z
    rw [Z] at A
    norm_num at A
    linarith
  have H : (p:ℚ) ≤ (j:ℚ)+k := by exact_mod_cast W
  have G : 3 ≤ (k:ℚ) := by exact_mod_cast (show 3≤k by omega)
  have D : ((p:ℚ)-1)*((k:ℚ)-1) > (p:ℚ) := by nlinarith
  have B := (mul_lt_mul_of_pos_right D (sub_pos.mpr R'))
  have J : (p:ℚ)-k+p/(p-1:ℚ) ≤ (p:ℚ)/(k-1:ℚ) := by linarith
  have T : 0 < (k:ℚ)-1 := by linarith
  have I : 0 < (p:ℚ)-1 := by linarith
  field_simp at J
  linarith only [B,J]

theorem long_of_cheap (H : Feasible p (m+1) n z) (O : 4<p)
    (K : Together p m z (range (p^(m+1)))) (X : u<p^m)
    (V : 2 ≤ #(shades (paint p m z u))) (L : cheap m (paint p m z) u) :
    long_pair p m z u := by
  by_contra D
  obtain ⟨A,B⟩ := price_rule H K X D
  have S : #(tones m (paint p m z)) ≤ p := by
    simpa only [ZMod.card] using card_le_univ (tones m (paint p m z))
  exact enough O V (card_le_card (on_path X)) S (fewer H (by omega) X)
    (L.resolve_left V.not_gt) A (B O)

#print axioms long_of_cheap
end
end Torus.Chain.Canopy.Tangent
