import TorusFiveArborPorchLaw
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

theorem linked (G:Layer 2 4 6 z f) (W:Orchard.Mixed 2 f)
    (S:3≤matrix (f ∘ put i) 1 o A) (X:x∈Caravan.slice f A i o) (Y:y∈Caravan.slice f A i o)
    (q:ℕ):Chord.Near 2 2 q z x y:=by
  have P:Prefix 3 1 6 (child (child z i) o):=(G.down W i).mono (W.upper i A) S
  obtain ⟨u₁,X₁,rfl⟩:=mem_image.mp X
  obtain ⟨v₁,Y₁,rfl⟩:=mem_image.mp Y
  obtain ⟨u,X₂,rfl⟩:=mem_image.mp X₁
  obtain ⟨v,Y₂,rfl⟩:=mem_image.mp Y₁
  apply Chord.Near.of_shared
  · rw [dx,dx,pow_two,←mul_assoc]
    exact dvd_mul_right _ _
  have K:=(pow_dvd_pow (3:ℤ) (by decide:2≤6)).trans
    (P u (mem_range.mp (mem_filter.mp X₂).1) v (mem_range.mp (mem_filter.mp Y₂).1))
  rw [dy G.good.lip,dy (Lip.sub G.good.lip i),show 2+2=(2+1)+1 by rfl,
    pow_succ' _ (2+1),pow_succ' _ 2]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ K)

theorem avoid_four (G:Layer 2 4 6 z f) (W:Orchard.Mixed 2 f)
    (S:3≤matrix (f ∘ put i) 1 o A):Good (matrix f 2) i A:=by
  intro u v L V X Y
  obtain ⟨I,J,K,r,R,U,Q⟩:=route i A L V
  have Z:Solid 3 1 ((f ∘ put i) ∘ put o) A:=Groups.enough S
  have B:(Caravan.slice f A i o).card=3:=(slice_size _ _ _ _).trans (full_size Z)
  exact Caravan.forbid G.good G.tint I J K R U Q (slice_sub _ _ _ _) B
    (fun _ X _ Y=>linked G W S X Y) X Y

end Torus.Pencil.Arbor.Depth.Porch
