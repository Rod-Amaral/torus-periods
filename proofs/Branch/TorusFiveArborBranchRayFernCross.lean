import TorusFiveArborBranchRayFernChunk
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


theorem OpenTips.four (Q:OpenTips 1 f) (H:Feasible 3 2 n z) (T:Tint 3 2 1 z f)
    (V:groupSize 3 2 f A=6)
    (R:r≠0) (D:∀x<3^2,f x=A → load 2 2 r z x≤1):
    Chunk 2 3 4 z f A:=by
  obtain ⟨i,X,W⟩:=Q.pair H T (by omega:4≤groupSize 3 2 f A)
  obtain ⟨B,Y⟩:=stripe_whole H.lip W (by omega)
  rw [X] at Y
  apply chunk (B:=B) (agree_digit T A)
  apply clump _ R _ _ Y
  · intro j
    rw [stripe_sum]
    exact Q.level V j
  intro l C U
  obtain ⟨x,X₁,E,L⟩:=stripe_point U
  exact ⟨(stripe_load T X₁ E L _).trans (D _ (put_lt l X₁) E),
    (stripe_load T X₁ E L _).trans (load_any H.free (put_lt l X₁) (neg_ne_zero.mpr R))⟩

theorem Deviant.cross (G:Deviant z f A n)
    (I:i≠l) (J:i≠h) (K:l≠h) (O:A≠B) (Y:A≠C) (Z:B≠C)
    (P:matrix f 2 l B=3 ∧ matrix f 2 h C=3 ∧ matrix f 2 h B=0 ∧ matrix f 2 l C=0):
    (∃U:F,4≤stripe 2 f (tint 3 3 z) A i U) ∧
    (∃U:F,stripe 2 f (tint 3 3 z) A l U=6) ∧
    (∃U:F,stripe 2 f (tint 3 3 z) A h U=6):=by
  have H:=G.good
  have T:=G.color
  have Q:=G.openTips
  have V:=G.full
  have M (j:F):matrix f 2 j A=6:=Q.level V j
  have E:=Q.binary_nine H T V (i:=l) (absent O Y Z P.2.2.2) O
  have E₁:=Q.binary_nine H T V (i:=h) (absent Y O Z.symm P.2.2.1) Y
  obtain ⟨B₁,D₁⟩:=stripe_whole H.lip E (by rw [M];decide)
  obtain ⟨B₂,D₂⟩:=stripe_whole H.lip E₁ (by rw [M];decide)
  rw [M] at D₁ D₂
  refine ⟨?_,⟨B₁,D₁⟩,⟨B₂,D₂⟩⟩
  obtain ⟨r,R,L,L₁⟩:=Lens.different3 i l h A B C I.symm J.symm K O Y.symm Z.symm
  have K₁:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  apply Chunk.stripe _ H.lip (by decide)
  apply (Q.down i).four (H.restrict i) (T.down H.lip i) (M i) R
  intro x X D
  have U:=Peak.limit H T (i:=i) R X D
  rw [rays_ext _ I J K,←L,←L₁,add_sub_cancel,add_sub_cancel,P.1,P.2.1] at U
  norm_num at U;omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
