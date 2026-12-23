import TorusFiveArborCaravanTrace
namespace Torus.Pencil.Arbor.Depth.Caravan
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}

theorem thick (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f) (Q:(q:F)=r) (R:r≠0)
    (I:i≠l) (J:i≠h) (K:l≠h) (D:B-A=r*(l-i)) (E:C₀-A=r*(h-i))
    (L:0<k) (U:k≤3) (N:12<matrix f 2 i A + matrix f 2 h C₀ + 3*k)
    (V:k≤(arc z x q (box f B l)).card):
    ∃o:F,k≤matrix (f ∘ put l) 1 o B:=by
  rw [←trace_size] at V
  obtain ⟨W,P,Y⟩:=exists_subset_card_eq V
  have B₁ (y:ℕ) (Z:y∈W):(W.filter (fun v:ℕ=>(y:F)≠v)).card+2≤W.card:=by
    obtain ⟨X,C,_⟩:=mem_filter.mp (P Z)
    have G:=Peak.limit H T R (mem_range.mp X) C
    rw [line_sum I J K D E] at G
    have :=trace_load H Q P Z
    omega
  obtain ⟨o,M⟩:=uniform (by omega:0<W.card) (by omega) B₁
  refine ⟨o,?_⟩
  rw [←pocket_size,←Y]
  apply card_le_card
  intro u E₁
  obtain ⟨X,U₀,_⟩:=mem_filter.mp (P E₁)
  have V₀:=enter (mem_range.mp X) U₀
  have R₀:put l u∈slice f B l o:=(slice_mem V₀).mpr (by rw [put_div];exact M u E₁)
  obtain ⟨v,V₁,L₀⟩:=mem_image.mp R₀
  rwa [←Sector.put_injective _ L₀]

end Torus.Pencil.Arbor.Depth.Caravan
