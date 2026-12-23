import TorusFiveArborBranchRayFernAcross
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


theorem choices (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (R:r≠0):
    A+r*(l-i)=B ∨ A+r*(l-i)≠B ∧ A+r*(l-i)≠A ∧ A+r*(h-i)=B:=
  (show ∀i l h A B r:F,i≠l → i≠h → l≠h → A≠B → r≠0 →
    A+r*(l-i)=B ∨ A+r*(l-i)≠B ∧ A+r*(l-i)≠A ∧ A+r*(h-i)=B by decide +kernel)
    _ _ _ _ _ _ I J K O R

theorem Apart.balanced (P:Apart a f i A B)
    (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f) (I:i≠l) (J:i≠h) (K:l≠h):
    matrix f (a+1) h B≤matrix f (a+1) l B:=by
  obtain ⟨C,Z,Y⟩:=Torus.Pencil.Trio.other P.diff
  obtain ⟨r,R,E,F₁⟩:=Lens.different3 i l h C A B I.symm J.symm K Y Z.symm P.diff.symm
  have U:0<matrix f (a+1) i C:=tricolor P.diff Y.symm Z.symm P.third
  have V:=Matrix.rays_bound H T U R
  rw [rays_ext _ I J K,←E,←F₁,add_sub_cancel,add_sub_cancel] at V
  have D:matrix f (a+1) l A+matrix f (a+1) l B=3^(a+1):=(P.off _ I).total P.diff
  omega

theorem Apart.thin (P:Apart a f i A B)
    (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (I:i≠l) (R:r≠0) (X:x<3^(a+1)) (C:f (put l x)=B):
    3*load (a+1) d r (child z l) x<matrix f (a+1) l B:=by
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  have M:=Peak.limit H T (i:=l) R X C
  rw [rays_ext _ I.symm K.symm J.symm] at M
  rcases choices I.symm K.symm J.symm P.diff.symm R with W|⟨Y,Z,W⟩
  · rw [W,P.full,pow_succ'] at M
    have :=P.broad _ I
    omega
  rw [W] at M
  have D:0<matrix f (a+1) i (B+r*(i-l)):=tricolor P.diff Y.symm Z.symm P.third
  have U:matrix f (a+1) h A+matrix f (a+1) h B=3^(a+1):=(P.off _ J.symm).total P.diff
  have :=P.balanced H T I J.symm K.symm
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
