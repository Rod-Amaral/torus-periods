import TorusFiveArborBranchRayFrostRoof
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


theorem Grove.odd_side (G:Grove 0 z f A B C) (Q:Thicket.Tight 0 f)
    (M:Quorum.Model 2 f D₀) (D:D₀.win C=0) (W:5≤D₀.win A):
    groupSize 3 3 f B=12:=by
  obtain ⟨L,V⟩:=Fern.nine.rows G.good G.color G.openTips
  rw [win_model V G.good G.color M] at D W
  have P (i:F):Local ((L i).win A) (matrix f 2 i A) (matrix f 2 i B) (matrix f 2 i C):=
    local9 (V i) G.ne G.left G.right (absent_row D i)
  have K (i l h:F) (I:i≠l) (J:i≠h) (K:l≠h) (U:0<matrix f 2 h C):=
    (limits_order V G.good G.color I J K G.ne G.left G.right D U).1
  have J:=Q A
  have Z:=Q B
  rw [matrix_sum f 2,sumcol] at J Z ⊢
  simp only [BranchRay.sum3] at W
  exact (ratio (P 0) (P 1) (P 2) W J Z
    (K 1 2 0 (by decide) (by decide) (by decide))
    (K 0 2 1 (by decide) (by decide) (by decide))
    (K 0 1 2 (by decide) (by decide) (by decide))).2.2.1

theorem Grove.odd (G:Grove 0 z f A B C):
    groupSize 3 3 f A≠13 ∨ groupSize 3 3 f B≠13:=by
  by_contra! L
  have Q:Thicket.Tight 0 f:=by
    intro X
    have H:=sum3labels f 3 G.ne G.left G.right
    have W:X=A ∨ X=B ∨ X=C:=(show ∀A B C X:F,A≠B→A≠C→B≠C→X=A∨X=B∨X=C by decide)
      _ _ _ _ G.ne G.left G.right
    norm_num only [Nat.reducePow] at H
    rcases W with rfl|rfl|rfl <;>omega
  obtain ⟨D,M,W⟩:=G.ledger
  have P:=M.scale.mass
  rw [Braid.row _ G.ne G.left G.right,W] at P
  norm_num only [Nat.reducePow] at P
  by_cases K:5≤D.win A
  · have :=G.odd_side Q M W K;omega
  have :=G.swap.odd_side Q M W (by omega)
  omega

def Shape (a b c w:ℕ):Prop:=
  12≤a ∧ 12≤b ∧ a+b+c=27 ∧ (a≠13 ∨ b≠13) ∧ a≤9+w ∧ b+w≤18

theorem Grove.shape (G:Grove 0 z f A B C) (M:Quorum.Model 2 f D₀) (D:D₀.win C=0):
    Shape (groupSize 3 3 f A) (groupSize 3 3 f B) (groupSize 3 3 f C) (D₀.win A):=by
  refine ⟨G.range.1,G.swap.range.1,sum3labels f 3 G.ne G.left G.right,G.odd,?_⟩
  have E:=M.scale.mass
  rw [Braid.row _ G.ne G.left G.right,D] at E
  have :=M.scale.room A
  have :=M.scale.room B
  rw [M.count,M.count]
  norm_num only [Nat.reducePow] at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
