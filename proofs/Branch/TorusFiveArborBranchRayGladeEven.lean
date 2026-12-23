import TorusFiveArborBranchRayGladeMeasure
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glade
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

theorem one_sign (R:r≠0)
    (Q:∀l B:F,matrix g a l B+Matrix.rays (matrix g a) l B r=3^a)
    (X:A≠B) (Y:A≠C) (Z:B≠C)
    (V:groupSize 3 (a+1) g C=0) (i:F):
    matrix g a i A=matrix g a (i+1) A:=by
  have K (l:F):matrix g a l C=0:=by
    obtain ⟨u,v,I,J,L⟩:∃u v:F,l≠u ∧ l≠v ∧ u≠v:=
      ⟨l+1,l-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) l⟩
    rw [sum_total _ _ _ I J L] at V
    omega
  have :=Ferry.total g a i X Y Z
  have :=Ferry.total g a (i+1) X Y Z
  have :=K i
  have :=K (i+1)
  rcases (show ∀A B C r:F,r≠0 → A≠B → A≠C → B≠C →
    (A+r=B ∧ A-r=C) ∨ (B+r=A ∧ B-r=C) by decide) A B C r R X Y Z with P|P
  · have L:=Q i A
    rw [Matrix.rays,P.1,P.2,K] at L
    omega
  have L:=Q i B
  rw [Matrix.rays,P.1,P.2,K] at L
  omega

theorem absent (D:∀i:F,27∣matrix g 4 i C)
    (T:∀i:F,2*matrix g 4 i C≤groupSize 3 5 g C)
    (P:groupSize 3 5 g C≤27):groupSize 3 5 g C=0:=by
  have U (i:F):matrix g 4 i C=0:=by
    have :=D i
    have :=T i
    omega
  rw [matrix_sum,sumcol,U,U,U]

theorem spread (D:∀i:F,27∣matrix g 4 i A)
    (T:∀i:F,matrix g 4 i A=matrix g 4 (i+1) A):
    81∣groupSize 3 5 g A:=by
  have X:=T 0
  have Y:=T 1
  rw [zero_add] at X
  rw [show (1:F)+1=2 by decide] at Y
  rw [matrix_sum,sumcol]
  have :=D 0
  omega

theorem miss9 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (O:OpenTips 4 g) (I:i≠l) (U:A≠B):
    Reciprocal.coverage 3 4 (Reciprocal.painted 5 l f B)<27:=by
  by_contra! L
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have P:=occupied I K L
  have D:=measure H T S I U L Q
  obtain ⟨_,u,v,w,X,Y,Z,E,F₁,F₂⟩:=Passage.several H T S Q O
  have V:=absent (fun j=>D j w) (fun j=>Passage.triangle H T S Q R P j w) F₂
  have M:=Foray.line_eq H T S R P Q
  have :=spread (fun j=>D j u) (one_sign R M X Y Z V)
  have :=spread (fun j=>D j v) (one_sign R M X.symm Z Y V)
  have :=label_total g 5 X Y Z
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Glade
