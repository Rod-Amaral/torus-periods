import TorusFiveArborLandingPort
namespace Torus.Pencil.Arbor.Depth.Landing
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay
variable {C₀ C₁:F}
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

-- Adapted from TorusFiveArborBranchRayPureBeam with one visible direction.
theorem one_classify (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (N:l≠i) (X:x<9) (C:f (put l x)=B):∃a b e,Shape z i a b e:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.ne) (sub_ne_zero.mpr N.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N.symm)).symm
  have H:=G.good.restrict i
  have T:=one_g_tint G S
  choose a b e D W using fun j:F=>trio_pair (H.restrict j) (T.down H.lip j)
  have F₁:=finite (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) r
  rw [tri_eta,tri_eta] at F₁
  have P:∀v:F,count (a 0) (b 0) v+count (a 1) (b 1) (v+r)+count (a 2) (b 2) (v-r)≤3:=by
    intro v
    rw [←W,←W,←W]
    exact one_projected G S N X C R E v
  have J:∀j v:F,0<count (a j) (b j) v→
      count (a (j+1)) (b (j+1)) (v-r)+count (a (j-1)) (b (j-1)) (v+r)≤3:=by
    intro j v V₁
    rw [←W] at V₁
    obtain ⟨y,Y⟩:=card_pos.mp V₁
    obtain ⟨Y,L⟩:=mem_filter.mp Y
    have U:=mem_range.mp Y
    have V₂:=cross_two T (i:=j) U L (-r)
    rw [←sub_eq_add_neg,sub_neg_eq_add] at V₂
    have K:=load_any (d:=2) H.free (put_lt j U) (neg_ne_zero.mpr R)
    rw [load_step H.lip] at K
    rw [←W,←W]
    exact V₂.trans ((Nat.le_add_right _ _).trans K)
  obtain ⟨U,V⟩:=F₁ R P J
  refine ⟨a 0,b 0,e,?_,?_⟩
  · intro j k
    rw [←U j,←V j]
    exact D j k
  intro j t
  rw [←U j,←V j]
  exact W j t


-- Adapted from TorusFiveArborBranchRayPureConstant with one visible direction.
theorem one_unequal (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (N:l≠i) (X:x<9) (C:f (put l x)=B) (D:Shape z i U₀ V E₀):U₀≠V:=by
  intro F₁
  subst V
  have H:=G.good.restrict i
  have T:=one_g_tint G S
  have K:Solid 3 2 (tint 3 3 z ∘ put i) U₀:=by
    intro y Y
    obtain ⟨j,w,W,rfl⟩:=breakdown Y
    have L:=D.value j (w:F)
    simpa [dot,pos,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using W:w<3)] using L
  have P:Prefix 3 2 3 (child z i):=
    fun x X y Y=>(T.diff X Y).mp ((K _ X).trans (K _ Y).symm)
  have Z:Quiet 3 2 (child z i):=quiet_prefix H.lip
    (fun x X y Y=>(pow_dvd_pow _ (by decide:2≤3)).trans (P _ X _ Y))
  have O:=G.opened.step G.good G.tint (i:=i) ⟨l,N,x,X,fun E=>G.ne (E.symm.trans C)⟩
  apply silent_nine H
  apply spareChain H
  intro d U
  rcases (show d=0 ∨ d=1 ∨ 1<d by omega) with rfl|rfl|L
  · refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [Z x X _ (mem_units.mpr one_ne_zero)];decide
  · refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [quiet_one H P _ X];decide
  exact (O _ L U).fill S


-- Adapted from TorusFiveArborBranchRayPureInside with one visible direction.
theorem one_blocked (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (R:r≠0):
    load 1 2 r (child (child z i) h) o.val=0:=by
  have K:∀u v r:F,u≠v → r≠0→1≤count u v (u+r)+count u v (u-r):=by decide
  have H:=G.good.restrict i
  have L:=cross_two (one_g_tint G S) (i:=h) (ZMod.val_lt o) F₁ r
  have W:=load_any (d:=2) H.free (put_lt h (ZMod.val_lt o)) R
  rw [load_step H.lip] at W
  rw [D.size,D.size] at L
  have :=K _ _ _ N R
  norm_num at W
  omega

theorem one_dim (G:Port z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (D:Shape z i U₀ V E₀) (N:U₀≠V) (F₁:dot z i h o=U₀) (F₂:dot z i h e=U₀):
    (3:ℤ)^5∣z (pos i h e)-z (pos i h o):=by
  by_cases L:e=o
  · rw [L,sub_self];exact dvd_zero _
  have K:Exact 3 0 ((e.val:ℤ)-o.val):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [eq_comm] using L
  have P:=one_equal_g G (pos_lt i h o) (S _ (put_lt h o.val_lt))
    (pos_lt i h e) (S _ (put_lt h e.val_lt)) (F₂.trans F₁.symm)
  rw [pos,pos,dy G.good.lip,dy (Lip.sub G.good.lip i)] at P ⊢
  let Z:=child (child z i) h
  have P₁:(3:ℤ)^(0+2)∣Z e.val-Z o.val:=by
    change (3:ℤ)^4∣3*(3*(Z e.val-Z o.val)) at P
    norm_num at P ⊢
    omega
  by_contra J
  have Q:¬(3:ℤ)^(0+1+2)∣Z e.val-Z o.val:=by
    change ¬(3:ℤ)^5∣3*(3*(Z e.val-Z o.val)) at J
    norm_num at J ⊢
    omega
  obtain ⟨r,R,W⟩:=sign (d:=2) K P₁ Q
  have H:=point_cost (by decide:0<1) e.val_lt K W
  rw [show load 1 2 r Z o.val=0 from one_blocked G S D N F₁ R] at H
  exact (by decide:¬3^0≤0) H

end Torus.Pencil.Arbor.Depth.Landing
