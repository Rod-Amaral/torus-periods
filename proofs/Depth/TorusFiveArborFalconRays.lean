import TorusFiveArborFalconAxes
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

def feeOf (S : F → Finset F) (i : F) := ∑ A ∈ S i, #(rays S i A)

theorem oneIff (Y : A ∈ S i) :
    (allR p).filter (fun r=>#(onLine S (r,A-r*i))=1) = rays S i A := by
  ext r
  let L := onLine S (r,A-r*i)
  have I : i ∈ L := mem_line.mpr (by simpa using Y)
  simp only [mem_filter,allR,mem_erase,mem_univ,and_true,mem_rays, Private, Y, true_and]
  refine and_congr_right (fun _=>?_ )
  constructor
  · intro E l N G
    have H : l ∈ L := mem_line.mpr (by
      change A-r*i+r*l ∈ S l
      rwa [show A-r*i+r*l=A+r*(l-i) by ring])
    exact N (card_le_one.mp (le_of_eq E) _ H _ I)
  intro Q
  apply card_eq_one.mpr
  refine ⟨i,eq_singleton_iff_unique_mem.mpr ⟨I,?_⟩⟩
  intro l G
  by_contra N
  apply Q l N
  rw [show A+r*(l-i)=A-r*i+r*l by ring]
  exact mem_line.mp G

theorem privateCount (S : F → Finset F) :
    #((board (allR p)).filter fun L=>#(onLine S L)=1) = ∑ i, feeOf S i := by
  rw [card_filter]
  have E (L:F × F) : (if #(onLine S L)=1 then 1 else 0) =
      #(onLine S L) * (if #(onLine S L)=1 then 1 else 0) := by
    split <;> simp_all
  calc
    _ = ∑ L ∈ board (allR p), #(onLine S L)*(if #(onLine S L)=1 then 1 else 0) :=
      sum_congr rfl fun L _=>E L
    _ = _ := by
      rw [incidence S (allR p) (fun L=>if #(onLine S L)=1 then 1 else 0)]
      refine sum_congr rfl (fun i _=>sum_congr rfl (fun A Y=>?_))
      rw [← card_filter,oneIff Y]

end

end Torus.Pencil.Arbor.Depth.Falcon
