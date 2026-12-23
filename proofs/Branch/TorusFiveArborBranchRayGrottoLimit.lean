import TorusFiveArborBranchRayGrottoParity
import TorusFiveArborPassageFresh
namespace Torus.Pencil.Arbor.Depth.BranchRay.Grotto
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade

theorem barrier (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (R:r≠0) (Y:81<Matrix.rays (matrix f 5) i A r)
    (I:i≠l) (U:A≠B) (P:9<Reciprocal.coverage 3 4 (Reciprocal.painted 5 l f B)):
    False:=by
  have E:0<Matrix.rays (matrix f 5) i A r:=by omega
  have M (h u:F) (D:0<matrix g 4 h u):28≤matrix g 4 h u:=by
    have :=Foray.cell_cost H T S R E Q D
    norm_num only [Nat.reduceAdd] at this
    omega
  obtain ⟨u,v,J,D⟩:=two M (Passage.triangle H T S Q R E)
  have V (h a:F):matrix g 4 h a=0 ∨ 54≤matrix g 4 h a:=by
    have :=M h a
    have :=Glade.small_cells H T S I U P Q J D h a
    omega
  have L (a:F):matrix g 4 0 a<81:=by
    by_contra! L
    exact Passage.fresh H (prefix_tint T) Q 0 a (Groups.enough L)
  have Z:matrix g 4 0 u+matrix g 4 0 v=81:=(D.down 0).total J
  have :=V 0 u
  have :=V 0 v
  have :=L u
  have :=L v
  omega

theorem limit (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (U:A≠B):matrix f 5 l B≤81:=by
  by_contra! L
  have P:9<Reciprocal.coverage 3 4 (Reciprocal.painted 5 l f B):=by
    have :=Glade.coverage_bound (b:=5) (k:=4) (by decide) l f B
    unfold matrix at L
    norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceSub] at *
    omega
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  apply barrier H T S (next_tint H.lip T S) R _ I U P
  obtain ⟨h,J,N⟩:=Torus.Pencil.Trio.other I
  rw [rays_ext _ I N.symm J.symm,←K,add_sub_cancel]
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Grotto
