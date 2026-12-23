import TorusFiveArborPrismChart
namespace Torus.Chain.Canopy.Prism
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.PrimeBudget
open scoped Classical
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Chain.Canopy.Energy
variable {ι κ : Type} {p a d b k j m n h t : ℕ} {u v : ι} {S : Finset ι}
variable {f : ι → Point}
noncomputable section
variable [Fact p.Prime] {r : ZMod p}
open Torus.Chain.Canopy.Last
variable {z : ℕ → ℤ} {T : Finset ℕ}

theorem quiet (K : Together p (k+d) z (range (p^a))) (R : r≠0) (J : j≤k) :
    front a j d r z = 0 := by
  apply sum_eq_zero
  intro x X
  apply sum_eq_zero
  intro y Y
  apply sum_eq_zero
  intro i I
  apply ite_eq_right
  rintro ⟨A,B⟩
  have E := mem_range.mp I
  exact Torus.Chain.no_deep R A
    ((pow_dvd_pow _ (show i+1+d ≤ k+d by omega)).trans (K _ X _ Y)) B

omit [Fact p.Prime] in
theorem shrink (K : Together p (k+d) z T) : Together p d z T :=
  fun _ X _ Y => (pow_dvd_pow _ (Nat.le_add_left _ _)).trans (K _ X _ Y)

theorem delay (H : Feasible p (k+m+1) (k+m+1+(k+d+h)+1) z)
    (K : Together p (k+d) z (range (p^(k+m+1)))) (R : r ≠ 0) :
    (p-1)*(∑ j ∈ range m, ((p^(k+m+1))^2-p*front (k+m+1) (k+j+1) d r z)) ≤
      (2+h*(p-1))*(p^(k+m+1))^2 := by
  rw [show k+d+h=d+(k+h) by omega] at H
  have B := cost_bound H (shrink K) r
  let N := p^(k+m+1)
  have Y : (∑ j ∈ range k, (N^2-p*front (k+m+1) (j+1) d r z)) = k*N^2 := by
    have X (j) (J : j ∈ range k) : N^2-p*front (k+m+1) (j+1) d r z = N^2 := by
      rw [quiet K R (mem_range.mp J),mul_zero,Nat.sub_zero]
    rw [sum_congr rfl X,sum_const,card_range,smul_eq_mul]
  rw [sum_range_add,Y,mul_add,show (2+(k+h)*(p-1))*N^2 =
    (p-1)*(k*N^2)+(2+h*(p-1))*N^2 by ring] at B
  exact Nat.le_of_add_le_add_left B

omit [Fact p.Prime] in
theorem wt_monotone {j k : ℕ} (J : j≤k) (X Y : ℤ) :
    wt j d r X Y ≤ wt k d r X Y :=
  sum_le_sum_of_subset_of_nonneg (range_mono J) (fun _ _ _ => Nat.zero_le _)

omit [Fact p.Prime] in
theorem front_monotone (J : j≤k) : front a j d r z ≤ front a k d r z :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ => wt_monotone J _ _

theorem last (H : Feasible p (k+m+1) (k+m+1+(k+d+h)+1) z)
    (K : Together p (k+d) z (range (p^(k+m+1)))) (R : r ≠ 0) :
    (p-1)*m*((p^(k+m+1))^2-p*front (k+m+1) (k+m) d r z) ≤
      (2+h*(p-1))*(p^(k+m+1))^2 := by
  apply le_trans _ (delay H K R)
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (le_of_eq (show m*((p^(k+m+1))^2-p*front (k+m+1) (k+m) d r z) =
    ∑ _j ∈ range m, ((p^(k+m+1))^2-p*front (k+m+1) (k+m) d r z) by simp))
  apply sum_le_sum
  intro j J
  have := mem_range.mp J
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (front_monotone (by omega))) _

end
end Torus.Chain.Canopy.Prism
