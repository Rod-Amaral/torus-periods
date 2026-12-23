import TorusFiveArborPrismRaw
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

def front (a j d : ℕ) (r : ZMod p) (z : ℕ → ℤ) :=
  ∑ x ∈ range (p^a), ∑ y ∈ range (p^a), wt j d r ((y:ℤ)-x) (z y-z x)

def chart (p d : ℕ) (z : ℕ → ℤ) (T : Finset ℕ) : ↥T → Point :=
  fun i => patch p d z i

theorem chart_contact (K : Together p d z T) (x y : ↥T) :
    contact j r (chart p d z T) x y ↔
      Exact p j ((y.val:ℤ)-x.val) ∧ matchAt p d j r ((y.val:ℤ)-x.val) (z y-z x) := by
  unfold contact
  apply and_congr_right
  intro _
  have E : z y-z x - (p:ℤ)^d*r.val*(y.val-x.val:ℤ) =
      (p:ℤ)^d*(cut r (chart p d z T) y-cut r (chart p d z T) x) := by
    rw [K.low_eq x.2 y.2]
    simp only [cut,chart,patch];ring
  rw [matchAt, Int.modEq_comm, Int.modEq_iff_dvd, E, add_comm (j+1) d, pow_add _ d,
    Int.mul_dvd_mul_iff_left (pow_ne_zero d (Int.natCast_ne_zero.mpr (prime p).ne_zero))]

theorem spent_eq (K : Together p d z (range (p^a))) (j : ℕ) (r : ZMod p) :
    spent j r (chart p d z (range (p^a))) univ = front a j d r z := by
  rw [spent,front,←sum_attach (range (p^a))]
  simp only [twice,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,←sum_attach (range (p^a))]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  by_cases B : contact i r (chart p d z (range (p^a))) x y
  · rw [ite_eq_left B,mul_one,ite_eq_left ((chart_contact K x y).mp B)]
  rw [ite_eq_right B,mul_zero,ite_eq_right (mt (chart_contact K x y).mpr B)]

theorem cost_bound (H : Feasible p (m+1) (m+1+(d+h)+1) z)
    (K : Together p d z (range (p^(m+1)))) (r : ZMod p) :
    (p-1)*(∑ j ∈ range m, ((p^(m+1))^2-p*front (m+1) (j+1) d r z)) ≤
      (2+h*(p-1))*(p^(m+1))^2 := by
  let T := range (p^(m+1))
  have X : ∀ i j : ↥T, i ≠ j →
      ¬ (p:ℤ)^(m+1) ∣ (patch p d z j).1-(patch p d z i).1 := by
    intro i j I D
    apply I
    change (p:ℤ)^(m+1) ∣ (j.val:ℤ)-i.val at D
    rw [←Int.natCast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at D
    exact Subtype.ext (D.eq_of_lt_of_lt (mem_range.mp i.2) (mem_range.mp j.2))
  have L : #(univ : Finset ↥T) = p^(m+1) := by simp [T]
  have A := deficit_bound (f:=chart p d z T) (K.rectangle H (Subset.refl _)) X L r
  simp only [deficit,L] at A
  simpa only [T,spent_eq K] using A

end
end Torus.Chain.Canopy.Prism
