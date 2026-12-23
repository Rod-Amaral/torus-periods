import TorusFiveArborBranchRayFrostFive
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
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


theorem price_seven (H:Feasible 3 2 (2+(d+b+1)) z) (Q:OpenTips 1 f)
    (G:Gain 2 d z f A) (L:5≤groupSize 3 2 f A):
    ∃w<3^2,f w=A ∧ 7≤need 2 b d z w:=by
  by_cases E:groupSize 3 2 f A=5
  · have K (i:F):matrix f 1 i A≤2:=(Q.down i).bound A
    have X:matrix f 1 0 A+matrix f 1 1 A+matrix f 1 2 A=5:=by
      rw [matrix_sum f 1,sumcol] at E
      exact E
    have M:∀i:F,PartialPrefix 3 1 d (child z i) (f ∘ put i) A:=
      fun i=>(G.2 i).share
    have :=K 0;have :=K 1;have :=K 2
    rcases (show matrix f 1 0 A=1 ∨ matrix f 1 1 A=1 ∨ matrix f 1 2 A=1 by omega) with W|W|W
    · exact price_five H G.share (by decide:(1:F)≠2) (by decide) (by decide) E
        (by omega) (by omega) W M
    · exact price_five H G.share (by decide:(0:F)≠2) (by decide) (by decide) E
        (by omega) (by omega) W M
    exact price_five H G.share (by decide:(0:F)≠1) (by decide) (by decide) E
        (by omega) (by omega) W M
  have B:=Q.bound A
  have U:groupSize 3 2 f A=6:=by norm_num at B;omega
  have V:groupSize 3 1 (f ∘ put 0) A=2:=Q.level U 0
  obtain ⟨x,X,C,D⟩:=Summit.pair_fee (Lip.sub H.lip 0) (G.2 0).share V b
  have F₁:=Groups.price_step H.lip G.share (i:=0) X C b
  refine ⟨_,put_lt (0:F) X,C,?_⟩
  norm_num only [Nat.reduceAdd] at F₁
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
