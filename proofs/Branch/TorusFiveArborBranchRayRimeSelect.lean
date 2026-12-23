import TorusFiveArborBranchRayRimeScatter
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rime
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
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice

theorem minority (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54) (i:F):
    0<matrix f 3 i (A+1) ∨ 0<matrix f 3 i (A-1):=by
  have E:matrix f 3 i A=18:=Q.level V i
  have L:=Peak.three_labels (f ∘ put i) 3 A one_ne_zero
  unfold matrix at *
  norm_num only [Nat.reducePow] at L
  omega

theorem repeated (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54):
    ∃i l h B:F,i≠l ∧ i≠h ∧ l≠h ∧ B≠A ∧ 0<matrix f 3 l B ∧ 0<matrix f 3 h B:=by
  let m:=fun i:F=>matrix f 3 i (A+1)
  have D:∃i:F,(0<m (i+1) ∧ 0<m (i-1)) ∨ (m (i+1)=0 ∧ m (i-1)=0):=by
    by_contra! R
    have X:=R 0
    have Y:=R 1
    have Z:=R 2
    rw [zero_add,show (0:F)-1=2 by decide] at X
    rw [show (1:F)+1=2 by decide,sub_self] at Y
    rw [show (2:F)+1=0 by decide,show (2:F)-1=1 by decide] at Z
    omega
  obtain ⟨i,P⟩:=D
  have K:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) _
  rcases P with P|P
  · exact ⟨i,i+1,i-1,A+1,by simp,Ne.symm (by simp),K,by simp,P⟩
  exact ⟨i,i+1,i-1,A-1,by simp,Ne.symm (by simp),K,by simp,
    (minority Q V _).resolve_left (not_lt_of_ge P.1.le),(minority Q V _).resolve_left (not_lt_of_ge P.2.le)⟩

theorem aligned (H:Layer 3 3 6 z f) (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54):
    ∃i:F,PartialPrefix 3 3 4 (child z i) (f ∘ put i) A ∧ Narrow (child z i) (f ∘ put i) A:=by
  have D (i l h B:F) (I:i≠l) (J:i≠h) (K:l≠h) (Y:B≠A)
      (P:0<matrix f 3 l B) (M:0<matrix f 3 h B):
      Narrow (child z i) (f ∘ put i) A:=by
    intro r R x X C
    have :=matched_load H.good H.tint I J K Y P M R X C
    norm_num only [Nat.reducePow] at this
    omega
  by_cases W:∀i:F,PartialPrefix 3 3 4 (child z i) (f ∘ put i) A
  · obtain ⟨i,l,h,B,I,J,K,Y,P,M⟩:=repeated Q V
    exact ⟨i,W i,D i l h B I J K Y P M⟩
  push Not at W
  obtain ⟨l,L⟩:=W
  have E:∃i:F,PartialPrefix 3 3 4 (child z i) (f ∘ put i) A:=by
    by_contra! N
    exact scattered H Q V (fun i=>deviant H Q V (N i))
  obtain ⟨i,Y⟩:=E
  have I:i≠l:=by rintro rfl;exact L Y
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  have Z (B:F) (O:B≠A) (M:0<matrix f 3 h B):Narrow (child z i) (f ∘ put i) A:=
    D i l h B I J.symm K.symm O (lt_of_lt_of_le (by decide:0<4) ((deviant H Q V L).minority O.symm)) M
  refine ⟨i,Y,?_⟩
  rcases minority Q V h with M|M
  · exact Z (A+1) (by simp) M
  exact Z (A-1) (by simp) M

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
