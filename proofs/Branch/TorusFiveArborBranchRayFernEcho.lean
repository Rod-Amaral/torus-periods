import TorusFiveArborBranchRayFernCommon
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


def Echo (m d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∃v:F→ℕ,(∀i:F,v i<3^m) ∧ (∀i:F,f (put i (v i))=A) ∧
    ∀i l:F,(3:ℤ)^(d+1)∣z (put l (v l))-z (put i (v i))

theorem Covers.echo (V:Covers m f A) (W:PartialPrefix 3 (m+1) (d+1) z f A):
    Echo m d z f A:=by
  choose v X D using V
  exact ⟨v,X,D,fun i l=>W _ (put_lt i (X i)) (D i) _ (put_lt l (X l)) (D l)⟩

theorem equal_echo (T:Tint 3 (m+1) d z f) (Q:0<N)
    (E:∀i:F,matrix f m i A=N)
    (V:∀r:F,r≠0 → ∀x<3^(m+1),f x=A → load (m+1) (d+1) r z x<N):
    Echo m (d+1) z f A:=by
  obtain ⟨B,W⟩:=common (stripe m f (tint 3 (d+1) z) A) Q
    (fun i=>(stripe_sum _ _ _ _ i).trans (E i)) (by
      intro i B L r R
      obtain ⟨x,X,C,D⟩:=stripe_point L
      exact lt_of_le_of_lt (stripe_load T X C D r) (V r R _ (put_lt i X) C))
  choose v X D U using fun i=>stripe_point (W i)
  refine ⟨v,X,D,fun i l=>?_⟩
  have K:=(T.diff (put_lt i (X i)) (put_lt l (X l))).mp ((D i).trans (D l).symm)
  exact equal_tint K ((U l).trans (U i).symm)

variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}

theorem echo (H:Feasible 3 (a+3) n z) (T:Tint 3 (a+3) d z f)
    (I:i≠l) (R:r≠0) (E:B-A=r*(l-i))
    (W:Echo (a+1) d (child z l) (f ∘ put l) B)
    (L:Reciprocal.Block 3 a 2 σ (child z i) Z)
    (X:x<3^2) (C:f (put i (σ x))=A):load 2 d r Z x=0:=by
  obtain ⟨v,V,D,Y⟩:=W
  let ψ:=fun h:F=>put l (put h (v h))
  let S:=univ.image ψ
  have K:∀u∈S,u<3^(a+1+(1+1)):=by
    intro u U
    obtain ⟨h,_,rfl⟩:=mem_image.mp U
    exact put_lt _ (put_lt _ (V _))
  have M:∀u∈S,Exact 3 0 ((u:ℤ)-put i (σ x)) ∧ matchAt 3 d 0 r ((u:ℤ)-put i (σ x)) (z u-z (put i (σ x))):=by
    intro u U
    obtain ⟨h,_,rfl⟩:=mem_image.mp U
    exact Sector.aim T (put_lt h (V _)) (L.bound _ X) (D _) C E I
  have U:=Reciprocal.trade (a:=1) H.free (L.prepend H.lip) (by omega) R X K M (by
    intro u U w W₁ N
    obtain ⟨h,_,rfl⟩:=mem_image.mp U
    obtain ⟨o,_,rfl⟩:=mem_image.mp W₁
    unfold ψ at N ⊢
    rw [dx,dy H.lip,wt_step,quiet_edge _ R (fun P=>N (by rw [dx,pow_succ'];exact mul_dvd_mul_left _ P))
      (Y h o),mul_zero])
  have J:Reciprocal.coverage 3 2 S=3:=by
    rw [Reciprocal.coverage,show S=univ.image ψ from rfl,image_image,card_image_of_injOn]
    · simp [ZMod.card]
    intro h _ o _ P
    have B₁:(↑(3:ℕ):ℤ)^2∣(ψ o:ℤ)-ψ h:=by
      rw [←Int.modEq_iff_dvd,←Nat.cast_pow,Int.natCast_modEq_iff]
      exact P
    have B₂:(↑(3:ℕ):ℤ)^1∣(put o (v o):ℤ)-put h (v h):=one_less (i:=l) B₁
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,put_cast] at B₂
    exact B₂
  norm_num only [Nat.reducePow,Nat.reduceAdd] at U
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
