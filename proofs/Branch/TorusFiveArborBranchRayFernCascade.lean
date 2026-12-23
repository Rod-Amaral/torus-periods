import TorusFiveArborBranchRayFernRelay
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


theorem cascade (V:Covers m f A) (P:PartialPrefix 3 (m+1) d z f A)
    (Q:∀r:F,r≠0 → ∀x<3^(m+1),f x=A → load (m+1) d r z x=0):
    PartialPrefix 3 (m+1) (d+1) z f A:=by
  have K {i l:F} {x y:ℕ} (I:l≠i) (X:x<3^m) (Y:y<3^m)
      (C:f (put i x)=A) (D:f (put l y)=A):
      (3:ℤ)^(d+1)∣z (put l y)-z (put i x):=by
    by_contra Z
    obtain ⟨r,R,M⟩:=Halves.slope P I X Y C D Z
    have B₁:=Pure.point_cost (by omega:0<m+1) (put_lt l Y) (exact_edge I _ _) M
    have B₂:=Q r R _ (put_lt i X) C
    rw [B₂] at B₁
    simp at B₁
  intro u U C w W D
  obtain ⟨i,x,X,rfl⟩:=breakdown U
  obtain ⟨l,y,Y,rfl⟩:=breakdown W
  obtain ⟨h,J,L⟩:=(show ∀i l:F,∃h:F,h≠i ∧ h≠l by decide) i l
  obtain ⟨v,V₁,E⟩:=V h
  have S:=dvd_sub (K J X V₁ C E) (K L Y V₁ D E)
  rwa [sub_sub_sub_cancel_left] at S

theorem OpenTips.span (Q:OpenTips (a+1) f)
    (P:groupSize 3 (a+2) f A=2*3^(a+1)):Covers (a+1) f A:=by
  intro i
  have W:0<matrix f (a+1) i A:=by rw [Q.level P];positivity
  unfold matrix at W
  obtain ⟨x,X⟩:=card_pos.mp W
  obtain ⟨X₁,C⟩:=mem_filter.mp X
  exact ⟨x,mem_range.mp X₁,C⟩

theorem descend (H:Lip 3 z) (P:PartialPrefix 3 (m+1) (d+1) z f A) (i:F):
    PartialPrefix 3 m d (child z i) (f ∘ put i) A:=by
  intro u U C v V E
  have W:=P _ (put_lt i U) C _ (put_lt i V) E
  rw [dy H,pow_succ'] at W
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp W

theorem Apart.relay (P:Apart (a+1) f i A B)
    (H:Feasible 3 (a+3) n z) (T:Tint 3 (a+3) d z f) (Q:OpenTips (a+2) f)
    (V:∀l:F,i≠l → PartialPrefix 3 (a+2) (d+1) (child z l) (f ∘ put l) B)
    {σ:ℕ→ℕ} {Z:ℕ→ℤ} (L:Reciprocal.Block 3 a 2 σ (child z i) Z)
    (R:r≠0) (X:x<3^2) (C:f (put i (σ x))=A):load 2 d r Z x=0:=by
  let l:=i+(B-A)/r
  have I:i≠l:=Ne.symm (by simp [l,div_ne_zero (sub_ne_zero.mpr P.diff.symm) R])
  have E:B-A=r*(l-i):=by
    rw [show l-i=(B-A)/r from add_sub_cancel_left _ _,mul_div_cancel₀ _ R]
  exact Fern.relay H T I R E ((Q.down l).covers (P.off _ I)) (V _ I) L X C

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
