import TorusFiveArborShuttleOver
namespace Torus.Pencil.Arbor.Depth.Shuttle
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

theorem price81 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (X:x<3^4) (C:f (put i (put l x))=A):need 4 1 6 (child (child z i) l) x<135:=by
  have K:=price_step H.lip (agree_digit T A) (i:=i) (put_lt l X) C 1
  have V:=(plant H T).budget.three (put_lt i (put_lt l X))
  have J:=Groups.cost_down (Lip.sub H.lip i) l 4 x
  rw [row_sum (i:=i) 5 f A zero_ne_one] at K
  have :=tricolor243 H T (i+1) A
  norm_num only [Nat.reducePow,Nat.reduceAdd] at V K J
  omega

theorem band81 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 4 ((f ∘ put i) ∘ put l) A B) (N:A≠B)
    (P:busy (matrix (f ∘ put i) 4) l A) (Q:busy (matrix (f ∘ put i) 4) l B):
    Band 2 6 (child (child z i) l) ((f ∘ put i) ∘ put l) A B:=by
  have W:=clear27 H T V N P Q
  have D:=local_node H T V N P
  have M:=rows9 D (local_node H T V.swap N.symm Q) W
  have C (h v u:F):matrix (((f ∘ put i) ∘ put l) ∘ put h) 2 v u≤6:=
    ((site81 H T i l).down W h).local_six (M h) v u
  exact ⟨D,by decide,fun h v=>C _ _ _,fun h v=>C _ _ _⟩

theorem neither (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (V:Binary 4 ((f ∘ put i) ∘ put l) A B) (N:A≠B)
    (P:busy (matrix (f ∘ put i) 4) l A) (Q:busy (matrix (f ∘ put i) 4) l B):
    27<matrix (f ∘ put i) 4 l A:=by
  by_contra! R
  have D:matrix (f ∘ put i) 4 l A + matrix (f ∘ put i) 4 l B=81:=V.total N
  obtain ⟨_,x,X,C,Y⟩:=full81 (band81 H T V.swap N.symm Q P)
    (show 54≤matrix (f ∘ put i) 4 l B by omega)
  exact (price81 (i:=i) (l:=l) H T X C).not_ge Y

end Torus.Pencil.Arbor.Depth.Shuttle
