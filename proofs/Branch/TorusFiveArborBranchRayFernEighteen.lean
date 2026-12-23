import TorusFiveArborBranchRayFernMinor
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


theorem rays_ext (M:F→F→ℕ) (I:i≠l) (J:i≠h) (K:l≠h) (r A:F):
    Matrix.rays M i A r=M l (A+r*(l-i))+M h (A+r*(h-i)):=by
  rcases (show ∀i l h:F,i≠l → i≠h → l≠h →
      l=i+1 ∧ h=i-1 ∨ l=i-1 ∧ h=i+1 by decide) i l h I J K with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [Matrix.rays,sub_eq_add_neg]
  simp [Matrix.rays,sub_eq_add_neg,add_comm]

theorem OpenTips.first9 (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 (d+2) z f)
    (V:groupSize 3 3 f A=18):
    ∃i:F,PartialPrefix 3 2 (d+3) (child z i) (f ∘ put i) A:=by
  obtain ⟨i,l,h,B,I,J,K,Y,P,W⟩:=Q.matched V
  let r:=(B-A)/(l-i)
  have E:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr Y) (sub_ne_zero.mpr I.symm)
  have Z:9<3*(matrix f 2 l B-1)+Matrix.rays (matrix f 2) l B r:=by
    rw [rays_ext _ I.symm K J,show B+r*(i-l)=A by linear_combination E,
      show B+r*(h-l)=A-(B-A) by
        rw [(show ∀i l h:F,i≠l → i≠h → l≠h → h-l=l-i by decide) _ _ _ I J K,←E]
        exact (show ∀A B:F,B+(B-A)=A-(B-A) by decide) _ _]
    have V₁:matrix f 2 i A=6:=Q.level V i
    have V₂:matrix f 2 h A=6:=Q.level V h
    have U:=Peak.three_labels (f ∘ put h) 2 A (sub_ne_zero.mpr Y)
    rw [add_sub_cancel] at U
    norm_num only [Nat.reducePow] at U
    unfold matrix at *
    omega
  have K₁:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  refine ⟨i,(Q.down i).six (H.restrict i) (T.down H.lip i) (Q.level V i) R ?_⟩
  intro x X C
  have N:=Zebra.enough H T X C I R E (Q.spots V l Y) Z (by omega)
  have M:=Peak.limit H T (i:=i) (neg_ne_zero.mpr R) X C
  rw [rays_ext _ J I K.symm,
    show A+-r*(h-i)=B by
      rw [(show ∀i l h:F,i≠l → i≠h → l≠h → h-i=-(l-i) by decide) _ _ _ I J K,neg_mul_neg,←E]
      ring] at M
  norm_num only [Nat.reducePow] at M
  omega

theorem OpenTips.eighteen (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 (d+2) z f)
    (V:groupSize 3 3 f A=18)
    (D:∀r:F,r≠0 → ∀x<3^3,f x=A → load 3 (d+3) r z x<6):
    PartialPrefix 3 3 (d+4) z f A:=by
  obtain ⟨i,P⟩:=Q.first9 H T V
  have E:groupSize 3 2 (f ∘ put i) A=6:=Q.level V i
  apply Peak.gather H.lip (agree_digit T A) P (by omega)
  rw [E];exact D

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
