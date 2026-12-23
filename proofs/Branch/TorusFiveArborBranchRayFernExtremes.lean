import TorusFiveArborBranchRayFernMinority
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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


theorem OpenTips.extremes (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (V:groupSize 3 3 f A=18) (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (W:¬PartialPrefix 3 2 3 (child z i) (f ∘ put i) A):
    (matrix f 2 l B=3 ∧ matrix f 2 h C=3 ∧ matrix f 2 h B=0 ∧ matrix f 2 l C=0) ∨
    (matrix f 2 h B=3 ∧ matrix f 2 l C=3 ∧ matrix f 2 l B=0 ∧ matrix f 2 h C=0):=by
  have P₁:=mt (fun D:0<matrix f 2 h B ∧ matrix f 2 h B≤matrix f 2 l B ∧ 2≤matrix f 2 l B=>
    Q.reach H T V I J K O.symm D.1 D.2.1 D.2.2) W
  have P₂:=mt (fun D:0<matrix f 2 l B ∧ matrix f 2 l B≤matrix f 2 h B ∧ 2≤matrix f 2 h B=>
    Q.reach H T V J I K.symm O.symm D.1 D.2.1 D.2.2) W
  have P₃:=mt (fun D:0<matrix f 2 h C ∧ matrix f 2 h C≤matrix f 2 l C ∧ 2≤matrix f 2 l C=>
    Q.reach H T V I J K Y.symm D.1 D.2.1 D.2.2) W
  have P₄:=mt (fun D:0<matrix f 2 l C ∧ matrix f 2 l C≤matrix f 2 h C ∧ 2≤matrix f 2 h C=>
    Q.reach H T V J I K.symm Y.symm D.1 D.2.1 D.2.2) W
  have D₁:matrix f 2 l A+matrix f 2 l B+matrix f 2 l C=9:=sum3labels _ _ O Y Z
  have D₂:matrix f 2 h A+matrix f 2 h B+matrix f 2 h C=9:=sum3labels _ _ O Y Z
  have :=Q.level V l
  have :=Q.level V h
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at *
  omega

theorem absent (O:A≠B) (Y:A≠C) (Z:B≠C) (P:groupSize 3 m f C=0):
    Binary m f A B:=by
  by_contra Q
  have :=tricolor O Y Z Q
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
