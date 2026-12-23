import TorusFiveArborBranchRayFrostlineMaximum
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}

theorem sparse (H:Lip 3 z) (P:PartialPrefix 3 3 3 z f A)
    (Q:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A) (K:5≤matrix f 2 i A)
    (I:i≠l) (J:i≠h) (N:l≠h) (X:x<3^2) (C:f (put i x)=A) (Y:y<3^2) (D:f (put l y)=A)
    (E:tint 3 3 z (put l y)≠tint 3 3 z (put i x))
    (M:Flow.toll 3 3 z (put i x) 3 1+Flow.toll 3 3 z (put i x) 3 2≤7):
    matrix f 2 h A<3:=by
  let a:=tint 3 3 z (put i x)
  let b:=tint 3 3 z (put l y)
  let r:=(a-b)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm E)) (sub_ne_zero.mpr I)
  have B:a=b+r*(i-l):=by unfold r;rw [div_mul_cancel₀ _ (sub_ne_zero.mpr I),add_sub_cancel]
  have F₁:Fixed 2 3 z f A i a:=pin H P Q X C
  have K₁:=F₁.hit H P I.symm Y D (C:=b) rfl B
  have V (t:F) {u:ℕ} (U:u<3^3) (T:f u=A):load 3 3 t z u≤Flow.toll 3 3 z (put i x) 3 t:=
    toll_ge U (P _ (put_lt i X) C _ U T) t
  have L₁:=K₁.trans (V _ (put_lt l Y) D)
  have M₁:Flow.toll 3 3 z (put i x) 3 r+Flow.toll 3 3 z (put i x) 3 (-r)≤7:=by
    rcases (show ∀r:F,r≠0 → r=1 ∧ -r=2 ∨ r=2 ∧ -r=1 by decide) r R with ⟨L,U⟩|⟨L,U⟩ <;>
      rw [U,L] <;>omega
  let g:=tint 3 3 z
  have Z:Orchard.bins 2 f g A i b=0:=by
    unfold Orchard.bins
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro u U
    obtain ⟨U,T,L⟩:=mem_filter.mp U
    exact E (L.symm.trans (F₁ _ (mem_range.mp U) T))
  have Z₁:Orchard.bins 2 f g A h b=0:=by
    unfold Orchard.bins
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro u U
    obtain ⟨U,T,L⟩:=mem_filter.mp U
    have W:a=b+(-r)*(i-h):=by
      rw [show i-h=-(i-l) by exact
        (show ∀i l h:F,i≠l → i≠h → l≠h → i-h=-(i-l) by decide) i l h I J N,neg_mul_neg]
      exact B
    have K₂:=F₁.hit H P J.symm (mem_range.mp U) T L W
    have L₂:=K₂.trans (V _ (put_lt h (mem_range.mp U)) T)
    omega
  have P₁:=(impact H P I.symm N J Y D (C:=b) rfl 1).trans (V _ (put_lt l Y) D)
  have P₂:=(impact H P I.symm N J Y D (C:=b) rfl 2).trans (V _ (put_lt l Y) D)
  have U:=ray_total 2 f g A l b
  dsimp only at U
  rw [rays_ext _ I.symm N J,rays_ext _ I.symm N J,rays_ext _ I.symm N J,zero_mul,zero_mul,
    add_zero,Z,Z₁,Duet.sizes,Braid.row _ I J N] at U
  unfold g matrix at U
  unfold matrix at *
  omega

theorem close (G:Layer 2 4 6 z f) (W:Orchard.Mixed 2 f)
    (Q:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A) (K:5≤matrix f 2 i A)
    (U:11≤groupSize 3 3 f A) (J:Bridge (matrix f 2) i A)
    (V:Sees z f A) (X:x<3^2) (C:f (put i x)=A) (L:12≤need 2 3 4 (child z i) x):
    PartialPrefix 3 3 4 z f A:=by
  have P:=agree_digit G.tint A
  have M:=maximum G.good.lip V P Q K U X C L (G.budget.three (put_lt i X))
  have D (u:ℕ) (Y:u<3^3) (T:f u=A):tint 3 3 z u=tint 3 3 z (put i x):=by
    obtain ⟨l,y,Y₁,rfl⟩:=breakdown Y
    by_cases I:i=l
    · subst l;exact pin G.good.lip P Q X C _ Y₁ T
    by_contra E
    obtain ⟨h,N,O⟩:=Torus.Pencil.Trio.other I
    have H:=sparse G.good.lip P Q K I O.symm N.symm X C Y₁ T E M
    obtain ⟨R,R₁,R₂⟩:=J h l O (Ne.symm I) N H
    exact E (forced V P G.good.lip Q (across G W R R₁ R₂) I (by omega) X C Y₁ T)
  intro x X C y Y T
  exact equal_tint (P _ X C _ Y T) ((D _ Y T).trans (D _ X C).symm)

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
