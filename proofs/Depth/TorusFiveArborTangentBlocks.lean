import TorusFiveArborTangentCapture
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
open Torus.Chain.Canopy.Energy Torus.Chain.Divide Torus.Pencil.Arbor.Depth
variable {S : Finset ℕ} {l c : ℕ}

variable {h : ℕ}

theorem mixed_count (O : 4<p) (H : Feasible p (m+1) n z)
    (K : Together p m z (range (p^(m+1))))
    (J : #(tones m (paint p m z)) ≤ s)
    (E : (h+1)*p^(s-1)*p*(p^m-#(mosaic p m z)) ≤ h*(p-1)*p^m) :
    ∃ S ⊆ range (p^m), (∀ u ∈ S, long_pair p m z u) ∧ p^m ≤ (h+1)*p^(s-1)*S.card := by
  let T := winners m (paint p m z)
  let V := mosaic p m z
  have B : T ⊆ range (p^m) := filter_subset _ _
  have M : V ⊆ range (p^m) := filter_subset _ _
  have L : p^m ≤ p^(s-1)*T.card :=
    (many m (paint p m z)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (prime p).pos
      (Nat.sub_le_sub_right J 1)))
  refine ⟨_,inter_subset_left.trans B,?_,capture B M L E⟩
  intro u X
  obtain ⟨A,C⟩ := mem_inter.mp X
  obtain ⟨D,I⟩ := mem_filter.mp C
  by_cases Z : #(shades (paint p m z u)) < 2
  · exact mono_long (by omega) H K D I Z
  exact long_of_cheap H O K (mem_range.mp (B A)) (le_of_not_gt Z) (mem_filter.mp A).2

/-- Count exceptional blocks of p groups, without requiring even one
    group to vary inside each of the other blocks. -/
theorem mixed_height (O : 4<p) (H : Feasible p (m+1) (2*(m+1)+c) z)
    (K : Together p m z (range (p^(m+1))))
    (J : #(tones m (paint p m z)) ≤ s)
    (E : (h+1)*p^(s-1)*p*(p^m-#(mosaic p m z)) ≤ h*(p-1)*p^m) :
    p+(m+1)*(p-1) < 4*(h+1)*p^(c+3+(s-1)) := by
  obtain ⟨S,A,B,C⟩ := mixed_count O H K J E
  rw [show 2*(m+1)+c=m+1+(c+m)+1 by omega] at H
  have D := pressure (by omega) H K A B C
  rw [pow_add p (c+3)]
  exact lt_of_lt_of_eq D (by ring)

theorem blocks (O : 4<p) (H : Feasible p (m+1) (2*(m+1)+c) z)
    (K : Together p m z (range (p^(m+1))))
    (V : ∀ u < p^m, mixed p m z u) :
    p+(m+1)*(p-1) < 4*p^(c+2+p) := by
  have J : #(tones m (paint p m z)) ≤ p := by
    simpa only [ZMod.card] using card_le_univ (tones m (paint p m z))
  have L : mosaic p m z = range (p^m) := filter_true_of_mem fun u X => V _ (mem_range.mp X)
  have D := mixed_height (h:=0) O H K J (by rw [L,card_range];simp)
  rwa [show c+3+(p-1)=c+2+p by omega,zero_add,mul_one] at D


/-- The layer m is mixed in almost every block of p groups. -/
theorem rare_flat (O : 4<p) (H : Feasible p (m+1) (2*(m+1)+c) z)
    (K : Together p m z (range (p^(m+1))))
    (E : 2*p^p*(p^m-#(mosaic p m z)) ≤ (p-1)*p^m) :
    p+(m+1)*(p-1) < 8*p^(c+2+p) := by
  have J : #(tones m (paint p m z)) ≤ p := by
    simpa only [ZMod.card] using card_le_univ (tones m (paint p m z))
  have D := mixed_height (h:=1) O H K J (by
    rw [mul_assoc (1+1) _ p,←pow_succ, Nat.sub_add_cancel (by omega:1≤p),one_mul]
    exact E)
  rw [show c+3+(p-1)=c+2+p by omega] at D
  exact D

end
end Torus.Chain.Canopy.Tangent
