import TorusFiveArborBranchRayFloeCapacity
namespace Torus.Pencil.Arbor.Depth.BranchRay.Floe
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

theorem split_down (M:Rich (m+2) (t+1) D z f A)
    (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) (t+1) z f)
    (N:A≠B) (Q:∀l:F,l≠i→3^m<matrix f (m+1) l B):
    Rich (m+1) t D (child z i) (f ∘ put i) A:=by
  intro d K W r R x X C
  by_cases L:d=t+1
  · subst d
    let l:=i-(A-B)/r
    have P:l≠i:=by simp [l,div_ne_zero (sub_ne_zero.mpr N) R]
    have V:A-B=r*(i-l):=by
      rw [show i-l=(A-B)/r from sub_sub_cancel _ _,mul_div_cancel₀ _ R]
    have N₀:0<groupSize 3 (m+1) (f ∘ put l) B:=lt_trans (by positivity) (Q l P)
    obtain ⟨y,Y⟩:=card_pos.mp N₀
    obtain ⟨Y,B₁⟩:=mem_filter.mp Y
    have Y₁:=mem_range.mp Y
    obtain ⟨E,F₁⟩:=aim T X Y₁ (I:=i) (L:=l) C B₁ V P
    obtain ⟨q,_,U,F₂⟩:=extend E F₁ (by omega:0<m+2)
    obtain ⟨w,W₁,B₂,V₁⟩:=Floe.enough H P (q:=q) (by rw [U];exact R) X (Q l P) (t+1)
    obtain ⟨E',F'⟩:=aim T X W₁ (I:=i) (L:=l) C B₂ V P
    obtain ⟨q',_,U',F₃⟩:=extend E' F' (by omega:0<m+2)
    exact ⟨q,q',U,U',separate F₃ V₁,anchor_limit H (put_lt l Y₁) E (by rw [U];exact R) F₂,
      anchor_limit H (put_lt l W₁) E' (by rw [U'];exact R) F₃⟩
  obtain ⟨q,q',U,U',E,J,J'⟩:=M _ (by omega) W r R _ (put_lt i X) C
  exact ⟨q,q',U,U',E,Bound.down H.lip J,Bound.down H.lip J'⟩


end Torus.Pencil.Arbor.Depth.BranchRay.Floe
