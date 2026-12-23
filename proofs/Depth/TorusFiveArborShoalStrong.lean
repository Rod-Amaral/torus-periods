import TorusFiveArborShoalSight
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

theorem site81 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (i l:F):
    Layer 3 3 6 (child (child z i) l) ((f ∘ put i) ∘ put l):=by
  have W (i:F):Orchard.Mixed 4 (f ∘ put i):=fun _ _ S=>no81 H T S
  exact ((plant H T).down (grown W) i).down (W i) l

theorem clear27 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 4 ((f ∘ put i) ∘ put l) A B) (N:A≠B)
    (P:busy (matrix (f ∘ put i) 4) l A) (Q:busy (matrix (f ∘ put i) 4) l B):
    Orchard.Mixed 3 ((f ∘ put i) ∘ put l):=by
  have Y:0<3^3:=by decide
  have U:=(site81 H T i l).budget
  have M:=H.restrict i
  have L:=T.down H.lip i
  intro o C S
  rcases V _ (put_lt o Y) with K|K
  · rw [show C=A from (S _ Y).symm.trans K] at S
    exact single27 (local_node H T V N P) U (no81 H T) (exterior M L P) o S
  rw [show C=B from (S _ Y).symm.trans K] at S
  exact single27 (local_node H T V.swap N.symm Q) U (no81 H T) (exterior M L Q) o S

theorem clear81 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 4 ((f ∘ put i) ∘ put l) A B) (N:A≠B)
    (P:busy (matrix (f ∘ put i) 4) l A) (Q:busy (matrix (f ∘ put i) 4) l B):
    ¬ConstantClass 4 3 ((f ∘ put i) ∘ put l):=
  all_mixed (site81 H T i l) (clear27 H T V N P Q)
    (local_node H T V N P) (local_node H T V.swap N.symm Q)

end Torus.Pencil.Arbor.Depth.Shoal
