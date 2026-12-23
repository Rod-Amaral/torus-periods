import TorusFiveArborBranchRayFernCross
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


theorem enough (V:∀r:F,r≠0 → Screened m d z f A r) (I:i≠l)
    (Q:3^m<stripe m f (tint 3 d z) A i B+stripe m f (tint 3 d z) A l C):B=C:=by
  by_contra Y
  let r:=(C-B)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm Y)) (sub_ne_zero.mpr I.symm)
  have E:C-B=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  exact Q.not_ge ((V r R).add I E)

theorem Deviant.sixteen (G:Deviant z f A n)
    (V:∀r:F,r≠0 → Screened 2 3 z f A r):Chunk 3 4 16 z f A:=by
  obtain ⟨i,W⟩:=G.missing
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=by
    exact ⟨i+1,i-1,by simp,Ne.symm (by simp),(show ∀i:F,i+1≠i-1 by decide) _⟩
  let B:=A+1
  let C:=A-1
  have O:A≠B:=by simp [B]
  have Y:A≠C:=Ne.symm (by simp [C])
  have Z:B≠C:=(show ∀A:F,A+1≠A-1 by decide) _
  have P:(∃U:F,4≤stripe 2 f (tint 3 3 z) A i U) ∧
      (∃U:F,stripe 2 f (tint 3 3 z) A l U=6) ∧
      (∃U:F,stripe 2 f (tint 3 3 z) A h U=6):=by
    rcases G.openTips.extremes G.good G.color G.full I J K O Y Z W with E|E
    · exact G.cross I J K O Y Z E
    have :=G.cross J I K.symm O Y Z E
    exact ⟨this.1,this.2.2,this.2.1⟩
  obtain ⟨⟨U,P⟩,⟨D,E⟩,⟨F₁,L⟩⟩:=P
  obtain rfl:=enough (B:=U) (C:=D) V I (by norm_num;omega)
  obtain rfl:=enough (B:=U) (C:=F₁) V J (by norm_num;omega)
  apply chunk (B:=U) (agree_digit G.color A)
  rw [←ordered (fun j=>stripe 2 f (tint 3 3 z) A j U) I J K]
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
