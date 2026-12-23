import TorusFiveArborBranchRayFernDeviant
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


theorem ordered (g:F→ℕ) (O:A≠B) (Y:A≠C) (Z:B≠C):
    g A+g B+g C=g 0+g 1+g 2:=by
  rw [←Braid.row _ O Y Z, Braid.row _ (show (0:F)≠1 by decide) (by decide:(0:F)≠2) (by decide)]

theorem spread_one (M:F→F→ℕ) (R:r≠0)
    (Q:∀j:F,M j 0+M j 1+M j 2=2)
    (P:∀j u:F,0<M j u → Matrix.rays M j u r≤1 ∧ Matrix.rays M j u (-r)≤3)
    (E:M i B=2) (I:i≠l) (J:i≠h) (K:l≠h):
    M l B + M l (B-r*(l-i))=2 ∧
      (0<M l (B-r*(l-i)) → M h (B-r*(h-i))≤1):=by
  have D:r*(l-i)≠0:=mul_ne_zero R (sub_ne_zero.mpr I.symm)
  have V:M l (B+r*(l-i))=0:=by
    by_contra! L
    have :=(P _ _ (Nat.pos_of_ne_zero L)).1
    rw [rays_ext _ I.symm K J,show B+r*(l-i)+r*(i-l)=B by ring,E] at this
    omega
  constructor
  · have U:=ordered (M l) (A:=B) (B:=B-r*(l-i)) (C:=B+r*(l-i))
      (Ne.symm (by simp [D])) (by simp [D]) ((show ∀A r:F,r≠0 → A-r≠A+r by decide) _ _ D)
    rw [Q,V] at U;omega
  intro X
  have :=(P _ _ X).2
  rw [rays_ext _ I.symm K J,show B-r*(l-i)+ -r*(i-l)=B by ring,
    show B-r*(l-i)+ -r*(h-l)=B-r*(h-i) by ring,E] at this
  omega

theorem clump (M:F→F→ℕ) (R:r≠0)
    (Q:∀j:F,M j 0+M j 1+M j 2=2)
    (P:∀j u:F,0<M j u → Matrix.rays M j u r≤1 ∧ Matrix.rays M j u (-r)≤3)
    (E:M i B=2):4≤M 0 B+M 1 B+M 2 B:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=by
    exact ⟨i+1,i-1,by simp,Ne.symm (by simp),(show ∀i:F,i+1≠i-1 by decide) _⟩
  have :=spread_one M R Q P E I J K
  have :=spread_one M R Q P E J I K.symm
  have W:=ordered (fun j=>M j B) I J K
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
