import TorusFiveArborFalconPencil
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Falcon
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

open Torus.Pencil.Arbor.Depth.Narrow
variable {v₁ v₂ v₃ : ZMod p → ZMod p}
open Torus.Chain.Canopy Torus.Compression.Pivot.Majority.Rays.Fan.Tall
open Torus.Pencil.Arbor.Depth.Harbor

noncomputable section
open Torus.Pencil.Arbor.Depth.Horizon

def column (S : F → Finset F) (A : F) := #(onLine S (0,A))

theorem absent (K : ∀ i, S i ⊆ P) (Y : A ∉ P) : column S A = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i X
  apply Y
  apply K i
  simpa using mem_line.mp X

theorem included (K : ∀ i, S i ⊆ P) (a : ℕ) (H : 0 < a) :
    (∑ A ∈ P, (column S A)^a) = ∑ A:F, #(onLine S (0,A))^a := by
  refine sum_subset (f:=fun b=>(column S b)^a) (subset_univ P) ?_
  intro A _ Y
  rw [absent K Y, zero_pow H.ne']

theorem columnSize (K : ∀ i, S i ⊆ P) :
    (∑ A ∈ P, column S A) = size S := by
  have E := firstMoment S {0}
  rw [board,sum_product,sum_singleton,card_singleton,mul_one] at E
  have D := included K 1 (by decide)
  simp only [pow_one] at D
  exact D.trans E

theorem secondMoment (K : ∀ i, S i ⊆ P) :
    (∑ L ∈ board (allR p), #(onLine S L)^2) + (∑ i, #(S i)^2) +
      (∑ A ∈ P, (column S A)^2) = p*size S + (size S)^2 := by
  rw [included K 2 (by decide), ←secondAll S, board, board, sum_product, sum_product,
      add_right_comm,allR]
  rw [sum_erase_add _ _ (mem_univ 0)]

end

end Torus.Pencil.Arbor.Depth.Falcon
