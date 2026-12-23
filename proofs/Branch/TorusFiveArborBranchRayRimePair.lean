import TorusFiveArborBranchRayRimeScreen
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

theorem six_fee (H:Lip 3 z) (Q:OpenTips 1 f) (V:groupSize 3 2 f A=6)
    (G:Gain 2 d z f A) (b:ℕ) (X:x<3^2) (C:f x=A):7≤need 2 b d z x:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown (a:=1) X
  have P₁:PartialPrefix 3 1 d (child z i) (f ∘ put i) A:=(G.2 i).share
  have K₁:groupSize 3 1 (f ∘ put i) A=2:=Q.level V i
  have E:=Groups.price_step H G.share (i:=i) U C b
  have L:1≤need 1 b d (child z i) u:=by
    obtain ⟨o,w,W,rfl⟩:=breakdown (a:=0) U
    have D:=Groups.price_step (Lip.sub H i) P₁ (i:=o) W C b
    have K:groupSize 3 0 ((f ∘ put i) ∘ put o) A≤1:=
      le_trans (card_filter_le _ _) (card_range _).le
    norm_num only [Nat.reduceAdd] at D
    omega
  norm_num only [Nat.reduceAdd] at E
  omega

theorem six_toll (H:Lip 3 z) (Q:OpenTips 1 f) (V:groupSize 3 2 f A=6)
    (G:Gain 2 d z f A) (L:∀w<3^2,f w=A→need 2 (b+1) d z w≤7)
    (X:x<3^2) (C:f x=A) (R:r≠0):
    Flow.toll 3 2 z x d r=0 ∨ 3≤Flow.toll 3 2 z x d r:=by
  have U (i:F):matrix f 1 i A=2:=Q.level V i
  obtain ⟨κ,D⟩:=blocks G.share H (fun i=>(G.2 i).share)
  have E (i l h:F) (I:i≠l) (J:i≠h) (K:l≠h):
      ∃u:ℕ,Flow.toll 3 2 z x d r=amount 2 2 (slopeAt κ i l) (slopeAt κ i h) r+3*u:=by
    obtain ⟨y,Y,T,B⟩:=Summit.pair_fee (Lip.sub H i) (G.2 i).share (U i) (b+1)
    have E₁:=stable_toll (put_lt i Y) (G.share _ X C _ (put_lt i Y) T) r
    have E₂:=stable_toll X (G.share _ (put_lt i Y) T _ X C) r
    have W:=L _ (put_lt i Y) T
    have M:=price_eq H G.share (i:=i) Y T (D i y Y T) (b:=b)
      (by rw [U,V];norm_num only [Nat.reduceAdd];omega) R
    rw [rays_ext _ I J K,D.bin I,D.bin J,U,U] at M
    exact ⟨_,(le_antisymm E₂ E₁).trans M⟩
  obtain ⟨u,F₀⟩:=E 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨v,F₁⟩:=E 1 0 2 (by decide) (by decide) (by decide)
  obtain ⟨w,F₂⟩:=E 2 0 1 (by decide) (by decide) (by decide)
  rw [slopeAt.swap κ 1 0] at F₁
  rw [slopeAt.swap κ 2 0,slopeAt.swap κ 2 1] at F₂
  unfold amount at F₀ F₁ F₂
  split_ifs at F₀ F₁ F₂ <;>omega

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
