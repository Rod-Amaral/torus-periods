import TorusFiveArborBranchRayFernToward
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


theorem OpenTips.binary_nine (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (V:groupSize 3 3 f A=18) (D:Binary 2 (f ∘ put i) A B) (O:A≠B):
    PartialPrefix 3 2 3 (child z i) (f ∘ put i) A:=by
  have K:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have P:=binary (H.restrict i) (T.down H.lip i) (Q.down i) D O
  have L (l:F):matrix (f ∘ put i) 1 l A=2:=(Q.down i).level (Q.level V i) l
  have W:=agree_digit (T.down H.lip i) A
  obtain ⟨r,R,S⟩:=OpenTips.shade (f:=f) (i:=i) (a:=0) (m:=1) Q H T
    (Reciprocal.Block.same 3 2 (child z i)) W
  exact Screened.uniform (f:=f ∘ put i) S R (H.restrict i) W (fun l=>by rw [L];decide) (whole_pair P L)

theorem OpenTips.reach (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 (d+2) z f)
    (V:groupSize 3 3 f A=18) (I:i≠l) (J:i≠h) (K:l≠h) (Y:B≠A)
    (P:0<matrix f 2 h B) (W:matrix f 2 h B≤matrix f 2 l B) (D:2≤matrix f 2 l B):
    PartialPrefix 3 2 (d+3) (child z i) (f ∘ put i) A:=by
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
  apply (Q.down i).six (H.restrict i) (T.down H.lip i) (Q.level V i) R
  intro x X C
  have N:=Zebra.enough H T X C I R E (Q.spots V l Y) Z (by omega)
  have M:=Peak.limit H T (i:=i) (neg_ne_zero.mpr R) X C
  rw [rays_ext _ J I K.symm,
    show A+-r*(h-i)=B by
      rw [(show ∀i l h:F,i≠l → i≠h → l≠h → h-i=-(l-i) by decide) _ _ _ I J K,neg_mul_neg,←E]
      ring] at M
  norm_num only [Nat.reducePow] at M
  omega

theorem sum3labels (f:ℕ→F) (m:ℕ) (O:A≠B) (Y:A≠C) (Z:B≠C):
    groupSize 3 m f A+groupSize 3 m f B+groupSize 3 m f C=3^m:=by
  have E:=Peak.three_labels f m A (sub_ne_zero.mpr O.symm)
  rw [add_sub_cancel,(show ∀A B C:F,A≠B → A≠C → B≠C → A-(B-A)=C by decide) _ _ _ O Y Z] at E
  exact E

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
