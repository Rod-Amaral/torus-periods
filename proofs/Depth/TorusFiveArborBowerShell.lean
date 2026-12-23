import TorusFiveArborBowerLarge
namespace Torus.Pencil.Arbor.Depth.Bower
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
open Torus.Pencil.Arbor.Depth.Shoal
variable {b₁' b₂' t₁ t₂: F} {u₄:ℤ}
open Torus.Pencil.Arbor.Depth.Shuttle
open Torus.Pencil.Arbor.Depth.BranchRay.Fern

structure Shell (z:ℕ→ℤ) (f:ℕ→F) (A B:F):Prop where
  good:Feasible 3 4 12 z
  tint:Tint 3 4 3 z f
  ne:A≠B
  margin:Margin 3 27 z f A
  shield:Sector.Shield 3 4 3 6 z f A

theorem Shell.opened (G:Shell z f A B):OpenLevels 3 3 3 6 z f A:=
  fun d K W=>⟨1,one_ne_zero,fun x X C=>G.margin d K W _ one_ne_zero x X C⟩

theorem Shell.change (G:Shell z f A B) (E:A≠C₀):Shell z f A C₀:=
  ⟨G.good,G.tint,E,G.margin,G.shield⟩

theorem local_shell (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (N:A≠B) (P:busy (matrix (f ∘ put i) 4) l A):
    Shell (child (child z i) l) ((f ∘ put i) ∘ put l) A B:=by
  have K:=H.restrict i
  have Q:=T.down H.lip i
  have S:=tricolor_dirs H T i A
  refine ⟨K.restrict l,Q.down K.lip l,N,?_,
    ((Shelter.root 5 5 z f A).shield.down H T (access S)).down K Q (access P)⟩
  intro d D W r R x X C
  rcases (show d=4 ∨ d=5 by omega) with rfl|rfl
  · have J:=Peak.limit K Q R (i:=l) (A:=A) X C
    have E:=Peak.positive (M:=matrix (f ∘ put i) 4) (i:=l) (A:=A) P R
    norm_num only [Nat.reducePow,Nat.reduceAdd] at J ⊢
    omega
  have J:=Peak.limit H T R (i:=i) (A:=A) (put_lt l X) C
  have E:=Peak.positive (M:=matrix f 5) (i:=i) (A:=A) S R
  rw [load_step K.lip] at J
  norm_num only [Nat.reducePow,Nat.reduceAdd] at J ⊢
  omega

theorem see_all (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A) (B:F):
    0<matrix (f ∘ put i) 4 l B:=by
  by_contra! L
  obtain ⟨u,v,N,E⟩:=missing_pair (Nat.eq_zero_of_le_zero L)
  have D:ConstantClass 3 2 (((f ∘ put i) ∘ put l) ∘ put h):=
    ⟨0,by decide,fun y Y _=>(S y Y).trans (S _ (by decide)).symm⟩
  exact (binary81 H T E N).1 D.up

end Torus.Pencil.Arbor.Depth.Bower
