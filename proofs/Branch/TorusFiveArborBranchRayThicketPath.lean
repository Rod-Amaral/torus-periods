import TorusFiveArborBranchRayThicketTight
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


theorem readiness (K:m≤4):Ready m:=by
  interval_cases m
  · exact Fern.trio
  · exact Fern.nine
  · exact Fern.board
  · exact Fern.island
  exact Fern.ready243

theorem Tight.path (P:Tight m f) (Q:OpenTips (m+2) f)
    (H:Feasible 3 (m+3) n z) (T:Tint 3 (m+3) (m+2) z f)
    (G:Quorum.Model (m+2) f D₀)
    (O:A≠B) (Y:A≠C) (Z:B≠C) (X:D₀.win C=0) (W:3^(m+2)<2*D₀.win A) (J:m≤3):
    (12*3^m≤groupSize 3 (m+3) f A ∧ 12*3^m≤groupSize 3 (m+3) f B) ∧
    (Wind (m+2) 6 z f A → Gain (m+3) 6 z f A):=by
  induction m generalizing z f n D₀ with
  | zero=>
    obtain ⟨L,V⟩:=Fern.nine.rows H T Q
    rw [win_model V H T G] at X W
    obtain ⟨M,U⟩:=P.base V H T O Y Z X (by change 5≤∑i:F,(L i).win A;norm_num at W;omega)
    refine ⟨U,fun E=>?_⟩
    rcases M with M|M
    · exact M.gain E H T (by decide) O
    exact M.gain Q H T E (by decide) O
  | succ m ih=>
    obtain ⟨L,V⟩:=Ready.rows (a:=m+2) (readiness (by omega:m+2≤4)) H T Q
    rw [win_model V H T G] at X W
    have D (i:F):(L i).win C=0:=absent_row (L:=L) X i
    have R (i l:F):(L i).win A=(L l).win A:=by
      by_cases I:i=l
      · rw [I]
      obtain ⟨h,K,E⟩:=Torus.Pencil.Trio.other I
      apply (V.limits H T).rules.equal I E.symm K.symm O Y Z X
      have N:=(P.down h).live C
      rw [(V h).model.count,D] at N;omega
    have U (i:F):3^(m+2)<2*(L i).win A:=by
      rw [sum3,R 0 i,R 1 i,R 2 i,pow_succ'] at W
      omega
    have E:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have F₁ (i:F):=ih (P.down i) (Q.down i) (H.restrict i) (T.down H.lip i) (V i).model (D i) (U i) (by omega)
    constructor
    · rw [matrix_sum f (m+3),matrix_sum f (m+3),sumcol,sumcol,pow_succ']
      unfold matrix
      have :=(F₁ 0).1;have :=(F₁ 1).1;have :=(F₁ 2).1
      omega
    intro W₁
    apply W₁.join H.lip T (fun i=>⟨_,U i,(V i).model.win A⟩) _ (by omega)
    intro i
    apply (F₁ i).2
    apply W₁.down H T O _ i
    intro l
    have :=(F₁ l).1.2
    unfold matrix
    change 4*3^(m+3)≤9*groupSize 3 (m+3) (f ∘ put l) B
    rw [pow_add]
    norm_num only [Nat.reducePow]
    omega

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
