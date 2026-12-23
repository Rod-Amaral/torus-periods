import TorusFiveArborBranchRayFrostFour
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


theorem price_five (H:Feasible 3 2 (2+(d+b+1)) z) (P:PartialPrefix 3 2 d z f A)
    (I:i≠l) (J:i≠h) (K:l≠h) (E:groupSize 3 2 f A=5)
    (U:matrix f 1 i A=2) (V:matrix f 1 l A=2) (W:matrix f 1 h A=1)
    (M:∀i:F,PartialPrefix 3 1 d (child z i) (f ∘ put i) A):
    ∃w<3^2,f w=A ∧ 7≤need 2 b d z w:=by
  by_contra! L
  induction b generalizing d with
  | zero=>
    obtain ⟨κ,G⟩:=blocks P H.lip M
    obtain ⟨r,_,w,X,_,B⟩:=G.four H.lip P I J K U V W M
      (b:=0) (fun w Y C=>Nat.le_of_lt_succ (L w Y C))
    have Z:=top_limit (d:=d) H.free (by omega) X r
    norm_num at Z
    omega
  | succ b ih=>
    obtain ⟨κ,G⟩:=blocks P H.lip M
    obtain ⟨r,⟨Y,Z⟩,w,X,_,B⟩:=G.four H.lip P I J K U V W M
      (b:=b+1) (fun w Y C=>Nat.le_of_lt_succ (L w Y C))
    have R:r=0:=by
      by_contra R
      have :=load_any (d:=d) H.free X R
      norm_num at this
      omega
    rw [R,zero_mul,add_zero] at Y Z
    have D (x:ℕ) (X:x<3^2) (C:f x=A):tint 3 d z x=κ h:=by
      obtain ⟨o,y,Y₀,rfl⟩:=breakdown X
      rw [G _ _ Y₀ C]
      have O:o=i ∨ o=l ∨ o=h:=by
        by_contra! P₀
        have J₀:=Braid.row (fun t:F=>if t=o then 1 else 0) I J K
        have K₀:=single_le_sum (f:=fun t:F=>if t=o then 1 else 0)
          (fun _ _=>Nat.zero_le _) (mem_univ o)
        rw [J₀] at K₀
        simp [Ne.symm P₀.1,Ne.symm P₀.2.1,Ne.symm P₀.2.2] at K₀
      rcases O with rfl|rfl|rfl <;>first|rfl|exact Y.symm|exact Z.symm
    have P₁:PartialPrefix 3 2 (d+1) z f A:=fun x X C y Y E=>
      equal_tint (P _ X C _ Y E) ((D _ Y E).trans (D _ X C).symm)
    have R₀:0<groupSize 3 1 (f ∘ put h) A:=show 0<matrix f 1 h A by omega
    obtain ⟨x,X₀⟩:=card_pos.mp R₀
    obtain ⟨Y₀,C₀⟩:=mem_filter.mp X₀
    have X₁:=mem_range.mp Y₀
    have B₁:=Groups.price_step H.lip P₁ (i:=h) X₁ C₀ b
    have W₀:=L _ (put_lt h X₁) C₀
    rw [flow_parts] at W₀
    unfold matrix at W
    norm_num only [Nat.reduceAdd] at B₁
    have F₁:Fit 1 d z f A:=Fit.join H.lip (fun i=>by
      intro u U C v V E _
      rw [zero_add]
      exact M _ _ U C _ V E)
    have F₂:Fit 1 (d+1) z f A:=by
      apply F₁.raise
      intro r R y Y K
      have E₀:=toll_ge Y (P _ (put_lt h X₁) C₀ _ Y K) r
      norm_num only [Nat.reduceAdd,Nat.reducePow] at E₀ ⊢
      rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>omega
    apply ih (by rwa [show 2+(d+1+b+1)=2+(d+(b+1)+1) by omega]) P₁
    · intro l u U C v V J
      have :=subfit H.lip F₂ l _ U C _ V J (by simp)
      rw [zero_add] at this
      exact this
    intro w X C
    have :=L w X C
    rw [flow_parts] at this
    omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
