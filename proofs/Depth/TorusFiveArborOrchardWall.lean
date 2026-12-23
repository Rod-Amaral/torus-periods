import TorusFiveArborOrchardOuter
namespace Torus.Pencil.Arbor.Depth.Orchard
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


structure Edge (z:ℕ→ℤ) (f:ℕ→F) (A:F) (E:F→ℕ):Prop where
  lip:Lip 3 z
  early:PartialPrefix 3 2 7 z f A
  sum:total E=6
  limit:∀x<3^2,f x=A → ∀r:F,E r+3*load 2 7 r z x≤9

abbrev layout (z:ℕ→ℤ) (f:ℕ→F) (A:F):F→F→ℕ:=bins 1 f (tint 3 7 z) A

theorem Edge.inner (G:Edge z f A E) (X:x<3^1) (C:f (put i x)=A) (D:tint 3 7 z (put i x)=B)
    (r:F):E r+3*Matrix.rays (layout z f A) i B r+9*load 1 7 r (child z i) x≤9:=by
  have K:=G.limit _ (put_lt i X) C r
  rw [load_step G.lip] at K
  have V:=cross_bins G.early X C D r
  unfold layout
  omega

theorem Edge.bound (G:Edge z f A E) (K:groupSize 3 2 f A=7) (r:F):
    E r+3*Confluence.peak (layout z f A) r≤9:=by
  have W:E r≤9:=by
    obtain ⟨x,X⟩:=card_pos.mp (show 0<groupSize 3 2 f A by omega)
    have :=G.limit _ (mem_range.mp (mem_filter.mp X).1) (mem_filter.mp X).2 r
    omega
  have H (i u:F):E r+3*Zebra.hit (layout z f A) i u r≤9:=by
    unfold Zebra.hit
    split
    · omega
    next Q=>
      obtain ⟨x,X⟩:=card_pos.mp (Nat.pos_of_ne_zero Q)
      obtain ⟨X,C,D⟩:=mem_filter.mp X
      have :=G.inner (mem_range.mp X) C D r
      omega
  have J (i:F):E r+3*Zebra.peak (layout z f A) i r≤9:=by
    have :=H i 0
    have :=H i 1
    have :=H i 2
    simp only [Zebra.peak,Zebra.top]
    omega
  have :=J 0
  have :=J 1
  have :=J 2
  unfold Confluence.peak
  omega

end Torus.Pencil.Arbor.Depth.Orchard
