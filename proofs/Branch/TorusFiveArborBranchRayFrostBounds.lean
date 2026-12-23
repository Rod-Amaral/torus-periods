import TorusFiveArborBranchRayFrostStitch
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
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


def Order (a e k:ℕ):Prop:=0<a → e=k ∧ (e=1∨e=2 → a≤1)

set_option maxHeartbeats 4200000 in
theorem bounds {a b c d e f h j k l m n:ℕ}
    (P:Local a b c d) (Q:Local e f h j) (R:Local k l m n)
    (U:b+f+l≤15) (V:c+h+m≤15) (D:Order d e k) (J:Order j a k) (K:Order n a e):
    12≤b+f+l ∧ 12≤c+h+m:=by
  unfold Local at *
  unfold Order at *
  omega

theorem limits_order (G:Rows 1 z f L) (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C) (D:(merge L).win C=0):
    Order (matrix f 2 h C) ((L i).win A) ((L l).win A):=by
  intro W
  rw [matrix,(G h).model.count,absent_row D] at W ⊢
  let V:=G.limits H T
  have E:=V.rules.equal I J K O Y Z D (by omega)
  refine ⟨E,?_⟩
  have U:=(G l).model.scale.mass
  rw [Braid.row _ O Y Z,absent_row D] at U
  intro M
  have P₁:=V.boundary i l h A B C I J K O Y Z (by omega) (by omega) (by omega)
  have P₂:=V.boundary l i h B A C I.symm K J O.symm Z Y (by omega) (by omega) (by omega)
  norm_num only [Nat.reducePow] at U P₁ P₂
  omega

theorem twelve (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (O:A≠B) (Y:A≠C) (Z:B≠C) (M:Quorum.Model 2 f D₀) (D:D₀.win C=0)
    (U:groupSize 3 3 f A≤15) (V:groupSize 3 3 f B≤15):
    12≤groupSize 3 3 f A ∧ 12≤groupSize 3 3 f B:=by
  obtain ⟨L,G⟩:=Fern.nine.rows H T Q
  rw [win_model G H T M] at D
  have W (i:F):Local ((L i).win A) (matrix f 2 i A) (matrix f 2 i B) (matrix f 2 i C):=
    local9 (G i) O Y Z (absent_row D i)
  have K (i l h:F) (I:i≠l) (J:i≠h) (K:l≠h):=
    limits_order G H T I J K O Y Z D
  rw [matrix_sum f 2,sumcol] at U V
  rw [matrix_sum f 2,sumcol,matrix_sum f 2,sumcol]
  exact bounds (W 0) (W 1) (W 2) U V
    (K 1 2 0 (by decide) (by decide) (by decide)) (K 0 2 1 (by decide) (by decide) (by decide))
    (K 0 1 2 (by decide) (by decide) (by decide))

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
