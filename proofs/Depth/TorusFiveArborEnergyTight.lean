import TorusFiveArborNineTimes
import TorusFiveArborEnergyBreadth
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

/-- The suffix already needs the entire excess c. -/
theorem tight (O : 2<p) (H : Feasible p (d+(a+1)) (2*(d+(a+1))+c) z)
    (Q : 2*(a+1)+c ≤ heightIndex p (a+1))
    (R : U ⊆ range (p^d)) (B : ∀ r ∈ U, DeepAt p d (d+(a+1)) d z r)
    (T : Together p t z U) (M : t ≤ d) :
    (p+d*(p-1))*U.card ≤ (p+2+c*(p-1))*(p^(d-t)*p^d) := by
  have K (r) (A : r ∈ U) : starts p d (a+1) (d+0) z r := by
    refine ⟨B r A,fun F => ?_⟩
    have := F.toll O (by omega:0<a+1) H (mem_range.mp (R A))
    omega
  simpa only [pow_zero,one_mul,Nat.sub_zero] using one_gain O H R K T M (Nat.zero_le c)

theorem sharp_count (O : 2<p) (H : Feasible p (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (Q : 2*(a+1)+c ≤ heightIndex p (a+1))
    (P : Prefix p (t+1+(a+1)) t z) (R : U ⊆ range (p^t))
    (V : ∀ u ∈ U, splitAt p (t+1+(a+1)) t z u) :
    (p+(t+1)*(p-1))*(p^2*U.card) ≤
      ((p+(t+1)*(p-1))+p^4*(p+2+c*(p-1)))*p^t := by
  let W := eligible p t (t+1+(a+1)) z
  have B : W ⊆ range (p^(t+1)) := filter_subset _ _
  have K : Together p t z W := by
    intro x X y Y
    have L := Nat.pow_le_pow_right (prime p).pos
      (show t+1 ≤ t+1+(a+1) by omega)
    exact P _ ((mem_range.mp (B X)).trans_le L) _ ((mem_range.mp (B Y)).trans_le L)
  have A := tight O H Q B (fun _ X => (mem_filter.mp X).2) K (by omega)
  rw [Nat.add_sub_cancel_left,pow_one,pow_succ] at A
  apply (Nat.mul_le_mul_left _ (split_le O H P R V)).trans
  rw [mul_add,add_mul _ (p^4*(p+2+c*(p-1)))]
  apply Nat.add_le_add_left
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left (p^2) A).trans (le_of_eq (by ring))

theorem ternary (H : Feasible 3 (t+1+(a+1)) (2*(t+1+(a+1))+2) z)
    (F : 4 ≤ a+1)
    (P : Prefix 3 (t+1+(a+1)) t z) (R : U ⊆ range (3^t))
    (V : ∀ u ∈ U, splitAt 3 (t+1+(a+1)) t z u) :
    (2*t+5)*(9*U.card) ≤ (2*t+734)*3^t := by
  have Z := sharp_count (by decide : 2<3) H (Torus.Pencil.Fuse.Arbor.ternaryLower F) P R V
  rw [show 3+(t+1)*(3-1)=2*t+5 by omega, show 3^4*(3+2+2*(3-1))=729 by decide,
    show 2*t+5+729=2*t+734 by omega] at Z
  exact Z

theorem quarter (H : Feasible 3 (t+1+(a+1)) (2*(t+1+(a+1))+2) z)
    (F : 4 ≤ a+1) (J : 290 ≤ t)
    (P : Prefix 3 (t+1+(a+1)) t z) (R : U ⊆ range (3^t))
    (V : ∀ u ∈ U, splitAt 3 (t+1+(a+1)) t z u) :
    4*U.card < 3^t := by
  have Z := ternary H F P R V
  have L := Nat.mul_lt_mul_of_pos_right (show 4*(2*t+734)<9*(2*t+5) by omega)
    (Nat.pow_pos (by decide : 0<3) (n:=t))
  have K := lt_of_le_of_lt (Nat.mul_le_mul_left 4 Z) (show 4*((2*t+734)*3^t) < 9*(2*t+5)*3^t by rwa [←mul_assoc])
  apply Nat.lt_of_mul_lt_mul_left (a:=9*(2*t+5))
  exact lt_of_eq_of_lt (by ring) K

#print axioms tight
#print axioms ternary
#print axioms quarter
end Torus.Chain.Canopy.Energy
