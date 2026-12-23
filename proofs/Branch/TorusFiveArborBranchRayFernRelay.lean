import TorusFiveArborBranchRayFernLeader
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


theorem quiet_edge (m:ℕ) {X Z:ℤ} (R:r≠0) (Y:¬(3:ℤ)^1∣X) (V:(3:ℤ)^(d+1)∣Z):
    wt m d r X Z=0:=by
  unfold wt
  apply sum_eq_zero
  intro j _
  apply ite_eq_right
  rintro ⟨E,W⟩
  have K:j=0:=by
    by_contra! L
    exact Y ((pow_dvd_pow _ (show 1≤j by omega)).trans E.1)
  subst j
  have U:matchAt 3 d 0 0 X Z:=by
    unfold matchAt
    rw [Int.modEq_iff_dvd]
    simp only [ZMod.val_zero,Int.natCast_zero,mul_zero,zero_mul,zero_sub,dvd_neg]
    rw [show 0+1+d=d+1 by omega]
    exact V
  exact R (by simpa using Wave.compare E W U le_rfl)

def Covers (a:ℕ) (f:ℕ→F) (A:F):Prop:=∀i:F,∃x<3^a,f (put i x)=A

theorem OpenTips.covers (Q:OpenTips (a+1) f) (V:Binary (a+2) f A B):Covers (a+1) f B:=
  fun i=>colored (Q.down i) (V.down i)

variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}

theorem relay (H:Feasible 3 (a+3) n z) (T:Tint 3 (a+3) d z f)
    (I:i≠l) (R:r≠0) (E:B-A=r*(l-i))
    (W:Covers (a+1) (f ∘ put l) B)
    (Y:PartialPrefix 3 (a+2) (d+1) (child z l) (f ∘ put l) B)
    (L:Reciprocal.Block 3 a 2 σ (child z i) Z)
    (X:x<3^2) (C:f (put i (σ x))=A):load 2 d r Z x=0:=by
  choose v V D using W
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
      (Y _ (put_lt h (V h)) (D h) _ (put_lt o (V o)) (D o)),mul_zero])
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
