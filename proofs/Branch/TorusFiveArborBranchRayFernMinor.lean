import TorusFiveArborBranchRayFernBoard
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


theorem OpenTips.spots (Q:OpenTips 2 f) (V:groupSize 3 3 f A=18) (i:F) (Y:B≠A) (h:F):
    matrix (f ∘ put i) 1 h B≤1:=by
  let r:=B-A
  have E:matrix (f ∘ put i) 1 h A=2:=(Q.down i).level (Q.level V i) h
  have K:=Peak.three_labels ((f ∘ put i) ∘ put h) 1 A (sub_ne_zero.mpr Y)
  rw [add_sub_cancel] at K
  unfold matrix at *
  norm_num only [Nat.reducePow] at K
  omega

theorem OpenTips.matched (Q:OpenTips 2 f) (V:groupSize 3 3 f A=18):
    ∃i l h B:F,i≠l ∧ i≠h ∧ l≠h ∧ B≠A ∧ 2≤matrix f 2 h B ∧ matrix f 2 h B≤matrix f 2 l B:=by
  let m:=fun i:F=>matrix f 2 i (A+1)
  have D:∃i:F,(2≤m (i+1) ∧ 2≤m (i-1)) ∨ (m (i+1)≤1 ∧ m (i-1)≤1):=by
    by_contra! R
    have X:=R 0
    have Y:=R 1
    have Z:=R 2
    rw [zero_add,show (0:F)-1=2 by decide] at X
    rw [show (1:F)+1=2 by decide,sub_self] at Y
    rw [show (2:F)+1=0 by decide,show (2:F)-1=1 by decide] at Z
    omega
  obtain ⟨i,P⟩:=D
  have E:∃B:F,B≠A ∧ 2≤matrix f 2 (i+1) B ∧ 2≤matrix f 2 (i-1) B:=by
    rcases P with P|P
    · exact ⟨A+1,by simp,P⟩
    have L (l:F) (U:m l≤1):2≤matrix f 2 l (A-1):=by
      have K:=Peak.three_labels (f ∘ put l) 2 A one_ne_zero
      have J:matrix f 2 l A=6:=Q.level V l
      unfold m at U
      unfold matrix at U J ⊢
      norm_num only [Nat.reducePow] at K
      omega
    exact ⟨A-1,by simp,L _ P.1,L _ P.2⟩
  obtain ⟨B,Y,J,K⟩:=E
  have P₁:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) _
  rcases le_total (matrix f 2 (i+1) B) (matrix f 2 (i-1) B) with X|X
  · exact ⟨i,i-1,i+1,B,Ne.symm (by simp),by simp,P₁.symm,Y,J,X⟩
  exact ⟨i,i+1,i-1,B,by simp,Ne.symm (by simp),P₁,Y,K,X⟩

theorem OpenTips.six (Q:OpenTips 1 f) (H:Feasible 3 2 n z) (T:Tint 3 2 (d+1) z f)
    (V:groupSize 3 2 f A=6) (R:r≠0)
    (D:∀x<3^2,f x=A → load 2 (d+2) r z x<2 ∧ load 2 (d+2) (-r) z x≤2):
    PartialPrefix 3 2 (d+3) z f A:=by
  obtain ⟨i,X,P⟩:=Q.pair H T (by omega:4≤groupSize 3 2 f A)
  apply Zebra.gather H.lip T P (by omega) (fun j=>le_of_eq ((Q.level V j).trans X.symm)) R
  intro x W C
  have :=D x W C
  change 3*load 2 (d+2) r z x<groupSize 3 2 f A ∧ 3*load 2 (d+2) (-r) z x≤groupSize 3 2 f A
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
