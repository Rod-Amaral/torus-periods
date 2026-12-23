import TorusFiveArborBranchRayGuyotGlass
namespace Torus.Pencil.Arbor.Depth.BranchRay.Guyot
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
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale

theorem outside (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (L:groupSize 3 6 f A+2*q<729):
    ∃l B:F,i≠l ∧ A≠B ∧ q<matrix f 5 l B:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  obtain ⟨B,C,X,Y,Z⟩:∃B C:F,A≠B ∧ A≠C ∧ B≠C:=
    ⟨A+1,A-1,(show ∀A:F,A≠A+1 ∧ A≠A-1 ∧ A+1≠A-1 by decide) A⟩
  by_contra! R
  rw [sum_total _ _ _ I J K] at L
  have :=R _ _ I X
  have :=R _ _ I Y
  have :=R _ _ J X
  have :=R _ _ J Y
  have N:matrix f 5 i A=243:=full_size S
  have :=Ferry.total f 5 l X Y Z
  have :=Ferry.total f 5 h X Y Z
  have :=Grotto.peer H T S I J K X Y Z
  have :=Grotto.peer H T S I J K Y X Z.symm
  omega

theorem large (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (Z:63≤matrix g 4 l U₀) (R:r≠0):Matrix.rays (matrix f 5) i A r≤54:=by
  by_contra! L
  have P:¬Solid 3 5 g U₀:=fun V=>Passage.fresh H (prefix_tint T) Q l U₀
    (fun x X=>V _ (put_lt l X))
  have :=Foray.cell_bound H T S R Q P l
  norm_num only [Nat.reducePow,Nat.reduceAdd] at this
  omega

theorem two_signs (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (Z:63≤matrix g 4 l U₀) (L:groupSize 3 6 f A<675):
    ∃r:F,r≠0 ∧ 27<Matrix.rays (matrix f 5) i A r ∧ 0<Matrix.rays (matrix f 5) i A (-r):=by
  have X:=Passage.full_sums f A i 5
  have P:matrix f 5 i A=3^5:=full_size S
  have V:=large H T S Q Z one_ne_zero
  have W:=large H T S Q Z (by decide:(2:F)≠0)
  rw [P] at X
  norm_num only [Nat.reducePow,Nat.reduceAdd] at X
  by_cases Y:27<Matrix.rays (matrix f 5) i A 1
  · exact ⟨1,one_ne_zero,Y,by rw [show -(1:F)=2 by decide];omega⟩
  exact ⟨2,by decide,by omega,by rw [show -(2:F)=1 by decide];omega⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Guyot
