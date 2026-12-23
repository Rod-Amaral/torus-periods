import TorusFiveArborEnergyChild
namespace Torus.Chain.Canopy.Energy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
variable {ι : Type} {p a d b k j m n h t : ℕ} {u v : ι}
variable {f : ι → Point}
variable {S U : Finset ℕ} {x y r g c : ℕ} {z : ℕ → ℤ}
variable [Fact p.Prime] {s : ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Pencil.Arbor.Depth Torus.Chain.Divide Jump

theorem price_count (O : 2<p) (H : Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (P : Prefix p (t+1+(a+1)) t z) :
    (p+(t+1)*(p-1))*(eligible p t (t+1+(a+1)) z).card ≤
    p^2*expense p c*p^t := by
  let V := eligible p t (t+1+(a+1)) z
  have B : V ⊆ range (p^(t+1)) := filter_subset _ _
  have K : Together p t z V := by
    intro x X y Y
    have Q := Nat.pow_le_pow_right (prime p).pos
      (show t+1 ≤ t+1+(a+1) by omega)
    exact P _ ((mem_range.mp (B X)).trans_le Q) _ ((mem_range.mp (B Y)).trans_le Q)
  have A := proportion O H B (fun _ X => (mem_filter.mp X).2) K (by omega)
  rw [Nat.add_sub_cancel_left,pow_one,pow_succ] at A
  exact A.trans (le_of_eq (by ring))

/-- If the first t output digits agree, the proportion of groups in which
    the next digit varies is at most 1/p² + p²·expense(p,c)/(p+(t+1)(p-1)). -/
theorem first_split (O : 2<p) (H : Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (P : Prefix p (t+1+(a+1)) t z) (R : U ⊆ range (p^t))
    (V : ∀ u ∈ U, splitAt p (t+1+(a+1)) t z u) :
    (p+(t+1)*(p-1))*(p^2*U.card) ≤
      ((p+(t+1)*(p-1))+p^4*expense p c)*p^t := by
  have Q := price_count O H P
  apply (Nat.mul_le_mul_left _ (split_le O H P R V)).trans
  rw [mul_add,add_mul _ (p^4*expense p c)]
  apply Nat.add_le_add_left
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left (p^2) Q).trans (le_of_eq (by ring))

/-- When at least 1/q of the classes split, with q strictly smaller
    than p², this gives a height bound independent of the suffix length. -/
theorem breadth (O : 2<p) (H : Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (P : Prefix p (t+1+(a+1)) t z) (R : U ⊆ range (p^t))
    (V : ∀ u ∈ U, splitAt p (t+1+(a+1)) t z u)
    (M : p^t ≤ b*U.card) :
    (p+(t+1)*(p-1))*p^2 ≤ b*((p+(t+1)*(p-1))+p^4*expense p c) := by
  have Q := first_split O H P R V
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (prime p).pos (n:=t))
  apply (Nat.mul_le_mul_left _ M).trans
  rw [mul_assoc b]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left b Q)

#print axioms first_split
#print axioms breadth
end Torus.Chain.Canopy.Energy
