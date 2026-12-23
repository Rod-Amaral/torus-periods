import TorusFiveArborShoalOpen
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

theorem exterior (H:Feasible 3 5 13 z) (T:Tint 3 5 4 z f)
    (Q:busy (matrix f 4) i A):Outside (child z i) (f ∘ put i) A:=by
  intro r R x X C
  obtain ⟨l,L,y,Y,E⟩:=access Q r R
  obtain ⟨K,P⟩:=Sector.aim T (I:=i) (L:=l) X Y C rfl E L
  obtain ⟨q,_,U,F₁⟩:=Sector.extend K P (by decide:0<5)
  exact ⟨q,U,anchor_limit H (put_lt l Y) K (by rw [U];exact R) F₁⟩

theorem single27 (G:Node 3 z f A B) (U:Flow.Budget 3 3 3 4 5 z)
    (W:¬Solid 3 4 f A) (P:Outside z f A) (i:F) (S:Solid 3 3 (f ∘ put i) A):False:=by
  unfold Solid at W
  push Not at W
  obtain ⟨y,Y,K⟩:=W
  obtain ⟨l,x,X,rfl⟩:=breakdown Y
  have C:=(G.binary _ Y).resolve_left K
  have L:l≠i:=by rintro rfl;exact K (S x X)
  exact Rim.collapse (i:=i) (l:=l) (x:=x) ⟨G,S,L,X,C,U⟩ P

theorem tricolor_dirs (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f) (i A:F):
    busy (matrix f 5) i A:=by
  have K (r:F):0<Matrix.rays (matrix f 5) i A r:=
    lt_of_lt_of_le (tricolor243 H T (i+1) (A+r)) (Nat.le_add_right _ _)
  exact ⟨K 1,K 2⟩

theorem local_node (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 4 ((f ∘ put i) ∘ put l) A B) (N:A≠B) (P:busy (matrix (f ∘ put i) 4) l A):
    Node 3 (child (child z i) l) ((f ∘ put i) ∘ put l) A B:=by
  have K:=H.restrict i
  have Q:=T.down H.lip i
  have S:=tricolor_dirs H T i A
  refine ⟨K.restrict l,Q.down K.lip l,V,N,?_,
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

end Torus.Pencil.Arbor.Depth.Shoal
