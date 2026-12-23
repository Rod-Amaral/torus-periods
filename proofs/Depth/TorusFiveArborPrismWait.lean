import TorusFiveArborPrismDelay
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

def missing (j a d : ℕ) (r : ZMod p) (z : ℕ → ℤ) (x : ℕ) :=
  ∀ y < p^a, ∀ i < j, Exact p i ((y:ℤ)-x) → ¬matchAt p d i r ((y:ℤ)-x) (z y-z x)

def waiting (j a d : ℕ) (r : ZMod p) (z : ℕ → ℤ) :=
  (range (p^a)).filter (missing j a d r z)

theorem wait_le (H : Feasible p (m+1) n z) (R : r≠0) (J : j≤m+1) :
    p^(m+1)*#(waiting j (m+1) d r z) ≤ (p^(m+1))^2-p*front (m+1) j d r z := by
  let W := waiting j (m+1) d r z
  let N := p^(m+1)
  have B : W ⊆ range N := filter_subset _ _
  let f (x : ℕ) := ∑ y ∈ range N, wt j d r ((y:ℤ)-x) (z y-z x)
  have A (x) (X : x ∈ range N) : (if x ∈ W then N else 0)+p*f x ≤ N := by
    split
    · rename_i Y
      have V : f x = 0 := by
        apply sum_eq_zero
        intro y L
        apply sum_eq_zero
        intro i I
        exact ite_eq_right (fun P => (mem_filter.mp Y).2 _ (mem_range.mp L) _ (mem_range.mp I) P.1 P.2)
      simp [V]
    rw [zero_add]
    have K : f x ≤ load (m+1) d r z x :=
      sum_le_sum fun _ _ => wt_monotone J _ _
    exact (Nat.mul_le_mul_left p (K.trans (load_any H.free (mem_range.mp X) R))).trans_eq
      (pow_succ' _ _).symm
  have E := sum_le_sum A
  rw [sum_add_distrib,←mul_sum,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr B,
    sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul,mul_comm W.card] at E
  apply Nat.le_sub_of_add_le
  rw [sq]
  exact E

theorem wait_sum (H : Feasible p (k+m+1) (k+m+1+(k+d+h)+1) z)
    (K : Together p (k+d) z (range (p^(k+m+1)))) (R : r ≠ 0) :
    (p-1)*(∑ j ∈ range m, #(waiting (k+j+1) (k+m+1) d r z)) ≤
      (2+h*(p-1))*p^(k+m+1) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (prime p).pos (n:=k+m+1))
  rw [mul_left_comm _ (p-1),mul_sum,mul_left_comm _ (2+_),←sq]
  apply le_trans _ (delay H K R)
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro j J
  have := mem_range.mp J
  exact wait_le H R (by omega)

end
end Torus.Chain.Canopy.Prism
