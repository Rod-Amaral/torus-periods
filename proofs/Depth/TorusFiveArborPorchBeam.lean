import TorusFiveArborPorchLinked
namespace Torus.Pencil.Arbor.Depth.Porch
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
variable {b₁' b₂' t₁ t₂ : F}

theorem unique_hit (G:Layer 2 4 6 z f) (R:r≠0)
    (Q:(q:F)=r) (L:7≤Matrix.rays (matrix f 2) l B r)
    (Y:y<3^2) (C:f (put l y)=B) (V:v<3^2)
    (N:Chord.Near 2 2 q z x (put l y)) (M:Chord.Near 2 2 q z x (put l v)):(y:F)=v:=by
  by_contra Z
  have K:=Caravan.impact G.good Q N M Z
  have E:wt 2 2 r ((v:ℤ)-y) (child z l v - child z l y)≤load 2 2 r (child z l) y:=
    single_le_sum (f:=fun a:ℕ=>wt 2 2 r ((a:ℤ)-y) (child z l a - child z l y))
      (fun _ _=>Nat.zero_le _) (mem_range.mpr V)
  have D:=Peak.limit G.good G.tint R (i:=l) (A:=B) Y C
  norm_num only [Nat.reducePow,Nat.reduceAdd] at D
  omega

theorem three_rays (G:Layer 2 4 6 z f) (X:x∈box f A i) (I:i≠l) (R:r≠0) (D:B-A=r*(l-i))
    (L:7≤Matrix.rays (matrix f 2) l B r)
    (T:∀o:F,∃y:ℕ,y<3^2 ∧ (y:F)=o ∧ f (put l y)=B):3≤(shadows z x r (box f B l)).card:=by
  choose y Y E C using T
  have J (o:F):=Caravan.enter (i:=l) (Y o) (C o)
  choose q Q U using fun o:F=>Caravan.spread G.tint X (J o) I D
  have K:Function.Injective q:=by
    intro a b H
    have V:=U a
    rw [H] at V
    have M:=unique_hit G R (mem_filter.mp (Q b)).2 L (Y a) (C a) (Y b) V (U b)
    rw [E,E] at M
    exact M
  have S:univ.image q⊆shadows z x r (box f B l):=by
    intro u H
    obtain ⟨o,_,rfl⟩:=mem_image.mp H
    exact mem_filter.mpr ⟨Q o,⟨_,mem_filter.mpr ⟨J o,U o⟩⟩⟩
  have H:=card_le_card S
  rw [card_image_of_injective _ K,card_univ,ZMod.card] at H
  exact H

end Torus.Pencil.Arbor.Depth.Porch
