import TorusFiveArborPillarConclusion
namespace Torus.Pencil.Arbor.Depth.Shoal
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
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Pillar

def outsideSet (m:ℕ) (f g:ℕ→F) (A i B:F):Finset ℕ:=
  (range (3^(m+1))).filter fun y=>f y=A ∧ g y=B ∧ (y:F)≠i

structure Slack (m k j q R:ℕ) (f g:ℕ→F) (A i B:F):Prop where
  center:(pocket m f A i).card=k
  shade:∀y∈pocket m f A i,g y=B
  dual:R<2*k
  narrow:R+q<2*(k+j)
  large:∀l:F,j≤(pocket m f A l).card
  upper:∀r:F,r≠0 → ∀x<3^(m+1),f x=A → (track m f g A r x).card≤q
  bill:∀r:F,r≠0 → ∀x<3^(m+1),f x=A → ∀y<3^(m+1),f y=A →
    (track m f g A r x).card+(track m f g A (-r) y).card+(outsideSet m f g A i B).card≤R

theorem Slack.move (G:Slack m k j q R f g A i B) (X:x<3^(m+1)) (U:f x=A) (D:g x≠B):
    (x:F)≠i ∧ ∃r:F,r≠0 ∧ g x-B=r*((x:F)-i) ∧ pocket m f A i⊆track m f g A r x:=by
  have E:(x:F)≠i:=by
    obtain ⟨l,u,W,rfl⟩:=breakdown X
    rw [put_cast]
    intro I
    subst l
    exact D (G.shade _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr W,U⟩,rfl⟩))
  let r:=(g x-B)/((x:F)-i)
  have V:g x-B=r*((x:F)-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr E)).symm
  refine ⟨E,r,div_ne_zero (sub_ne_zero.mpr D) (sub_ne_zero.mpr E),V,?_⟩
  intro w W
  obtain ⟨Y,C,Q⟩:=pocket_info W
  refine mem_filter.mpr ⟨mem_range.mpr Y,C,by rw [Q];exact E.symm,?_⟩
  rw [G.shade _ W,Q]
  linear_combination -V

theorem Slack.direction (G:Slack m k j q R f g A i B) (X:x<3^(m+1)) (C:f x=A)
    (R:r≠0) (K:pocket m f A i⊆track m f g A r x)
    (Y:y<3^(m+1)) (U:f y=A) (D:g y≠B):
    g y-B=r*((y:F)-i):=by
  obtain ⟨_,s,S,V,M⟩:=G.move Y U D
  rcases (show ∀r s:F,r≠0 → s≠0 → s=r ∨ s= -r by decide) r s R S with W|W
  · rw [W] at V;exact V
  rw [W] at M
  have :=card_le_card K
  have :=card_le_card M
  have :=G.center
  have :=G.dual
  have :=G.bill _ R _ X C _ Y U
  omega


end Torus.Pencil.Arbor.Depth.Shoal
