import TorusFiveArborShoalTower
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

theorem per_nine (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f)
    (M:∀l:F,Orchard.Mixed 2 (f ∘ put l)) (V:Binary 4 f A B) (N:A≠B) (l i:F):
    3≤matrix (f ∘ put l) 2 i A ∧ matrix (f ∘ put l) 2 i A≤6:=by
  have P:=(G.down W l).local_six (M l) i B
  have K:matrix (f ∘ put l) 2 i A +matrix (f ∘ put l) 2 i B=9:=
    ((V.down l).down i).total N
  exact ⟨by omega,(G.down W l).local_six (M l) i A⟩

theorem per_group (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f)
    (M:∀l:F,Orchard.Mixed 2 (f ∘ put l)) (V:Binary 4 f A B) (N:A≠B) (l:F):
    9≤matrix f 3 l A ∧ matrix f 3 l A≤18:=by
  have J:=per_nine G W M V N l
  have :=J 0
  have :=J 1
  have :=J 2
  change 9≤groupSize 3 3 (f ∘ put l) A ∧ groupSize 3 3 (f ∘ put l) A≤_
  rw [matrix_sum,sumcol]
  omega

theorem no_large (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f)
    (M:∀l:F,Orchard.Mixed 2 (f ∘ put l)) (V:Binary 4 f A B) (N:A≠B)
    (Q:5≤matrix (f ∘ put l) 2 i A) (S:Solid 3 1 (((f ∘ put l) ∘ put i) ∘ put o) A):False:=by
  have L:=per_group G W M V N
  have P:Capped 3 3 6 (child z l) (f ∘ put l) A:=by
    intro r R x X C
    exact (Duet.reset (i:=l) (q:=18) V N G.good G.tint (fun h _=>(L h).2)).bound x X C r R
  have E:busy (matrix (f ∘ put l) 2) i A:=by
    have J:=per_nine G W M V.swap N.symm l
    have H (r:F) (R:r≠0):0<Matrix.rays (matrix (f ∘ put l) 2) i A r:=by
      have K:B=A+r ∨ B=A-r:=(show ∀A B r:F,A≠B → r≠0 → B=A+r ∨ B=A-r by decide) A B r N R
      unfold Matrix.rays
      rcases K with K|K
      · rw [←K]
        have :=J (i+1)
        omega
      rw [←K]
      have :=J (i-1)
      omega
    exact ⟨H 1 (by decide),H 2 (by decide)⟩
  have Z:=gather81 G W (M l) P E Q S (fun h=>(per_nine G W M V N l h).1)
  have :=L (l+1)
  have :=L (l-1)
  omega

end Torus.Pencil.Arbor.Depth.Shoal
