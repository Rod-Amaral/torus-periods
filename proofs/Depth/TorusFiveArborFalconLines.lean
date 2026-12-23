import TorusFiveArborFalconVariance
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

def onLine (S : F → Finset F) (L : F × F) : Finset F :=
  univ.filter (fun i=> L.2 + L.1*i ∈ S i)

theorem mem_line {L : F × F} : i ∈ onLine S L ↔ L.2 + L.1*i ∈ S i := by
  simp [onLine]

def board (D₀ : Finset F) := D₀ ×ˢ (univ : Finset F)

def allR (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := univ.erase 0

def size (S : F → Finset F) := ∑ i, #(S i)

theorem apart_sum (i r : F) (f : F × F → ℕ) :
    (∑ b : F, if i ∈ onLine S (r,b) then f (r,b) else 0) =
      ∑ A ∈ S i, f (r,A-r*i) := by
  rw [← sum_filter]
  refine sum_bij' (fun b _=> b+r*i) (fun A _=> A-r*i) ?_ ?_ ?_ ?_ ?_
  · exact fun _ X=>mem_line.mp (mem_filter.mp X).2
  · intro A X
    exact mem_filter.mpr ⟨mem_univ _,mem_line.mpr (by simpa using X)⟩
  · exact fun _ _=>add_sub_cancel_right _ _
  · exact fun _ _=>sub_add_cancel _ _
  intro b _
  rw [add_sub_cancel_right]

theorem incidence (S : F → Finset F) (D₀ : Finset F) (f : F × F → ℕ) :
    (∑ L ∈ board D₀, #(onLine S L) * f L) =
      ∑ i, ∑ A ∈ S i, ∑ r ∈ D₀, f (r,A-r*i) := by
  have E (L:F × F) : #(onLine S L) * f L =
      ∑ i:F, if i ∈ onLine S L then f L else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [E]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [board,sum_product,sum_comm (s:=S i)]
  exact sum_congr rfl fun r _=>apart_sum i r f

theorem firstMoment (S : F → Finset F) (D₀ : Finset F) :
    ∑ L ∈ board D₀, #(onLine S L) = size S * #D₀ := by
  simpa [size,sum_mul] using incidence S D₀ (fun _=>1)

theorem sizeR (p : ℕ) [Fact p.Prime] : #(allR p) = p-1 := by
  simp [allR,ZMod.card]

end

end Torus.Pencil.Arbor.Depth.Falcon
