import TorusFiveArborBranchRayFrostOdd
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


set_option maxHeartbeats 3200000 in
theorem fourth {a b c d e f h j k l m n:ℕ}
    (P:Shape a b c d) (Q:Shape e f h j) (R:Shape k l m n)
    (U:a+e+k≤39) (V:b+f+l≤39)
    (D:0<c→j=n) (J:0<h→d=n) (K:0<m→d=j):4≤c+h+m:=by
  unfold Shape at *
  omega

theorem Grove.fourth (G:Grove 1 z f A B C)
    (U:groupSize 3 4 f A≤39) (V:groupSize 3 4 f B≤39):
    4≤groupSize 3 4 f C:=by
  obtain ⟨_,M,D⟩:=G.ledger
  obtain ⟨L,R⟩:=Fern.board.rows G.good G.color G.openTips
  rw [win_model R G.good G.color M] at D
  have P (i:F):Shape (matrix f 3 i A) (matrix f 3 i B) (matrix f 3 i C) ((L i).win A):=
    (G.down i).shape (R i).model (absent_row D i)
  have W (i l h:F) (I:i≠l) (J:i≠h) (K:l≠h) (E:0<matrix f 3 h C):(L i).win A=(L l).win A:=by
    apply (R.limits G.good G.color).rules.equal I J K G.ne G.left G.right D
    rw [matrix,(R h).model.count,absent_row D] at E
    omega
  rw [matrix_sum f 3,sumcol] at U V ⊢
  exact Frost.fourth (P 0) (P 1) (P 2) U V (W 1 2 0 (by decide) (by decide) (by decide))
    (W 0 2 1 (by decide) (by decide) (by decide)) (W 0 1 2 (by decide) (by decide) (by decide))

theorem Grove.fourth729 (G:Grove 3 z f A B C) (i l:F):
    4≤weight 4 f C i l:=((G.down i).down l).fourth (G.roof i l) (G.swap.roof i l)

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
