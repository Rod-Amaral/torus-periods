import TorusFiveArborBranchRayThicketPack
namespace Torus.Pencil.Arbor.Depth.BranchRay.Thicket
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


def Local (w a b c:ℕ):Prop:=
  a+b+c=9 ∧ (w=0 ∧ b=6 ∨ w=1 ∧ a=4 ∧ 4≤b ∨ w=2 ∧ b=4 ∧ 4≤a ∨ w=3 ∧ a=6)

theorem local9 (G:Ledger 1 z f D₀) (O:A≠B) (Y:A≠C) (Z:B≠C) (P:D₀.win C=0):
    Local (D₀.win A) (groupSize 3 2 f A) (groupSize 3 2 f B) (groupSize 3 2 f C):=by
  have E:=G.model.scale.mass
  rw [Braid.row _ O Y Z,P,add_zero] at E
  have :=G.model.scale.room A
  have :=G.model.scale.room B
  have :=G.model.scale.small A
  have :=G.model.scale.small B
  have :=G.above A
  have :=G.above B
  constructor
  · exact sum3labels _ _ O Y Z
  rw [G.model.count,G.model.count]
  norm_num only [Nat.reducePow] at *
  omega

set_option maxHeartbeats 6000000 in
theorem ratio {a b c d e f h j k l m n:ℕ}
    (P:Local a b c d) (Q:Local e f h j) (R:Local k l m n)
    (X:5≤a+e+k) (U:b+f+l≤13) (V:c+h+m≤13)
    (D:0<d → e=k) (J:0<j → a=k) (K:0<n → a=e):
    a+e+k=6 ∧ 12≤b+f+l ∧ c+h+m=12 ∧
      ((a=2 ∧ e=2 ∧ k=2 ∧ 4≤b ∧ 4≤f ∧ 4≤l ∧ c=4 ∧ h=4 ∧ m=4) ∨
       (3≤c ∧ 3≤h ∧ 3≤m ∧ (b=6 ∨ b≤1) ∧ (f=6 ∨ f≤1) ∧ (l=6 ∨ l≤1) ∧
          (b=6 ∨ f=6 ∨ l=6))):=by
  unfold Local at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
