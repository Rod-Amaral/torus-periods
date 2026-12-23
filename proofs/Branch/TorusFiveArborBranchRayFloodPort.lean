import TorusFiveArborBranchRayFjordConclusion
namespace Torus.Pencil.Arbor.Depth.BranchRay.Flood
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
open Torus.Pencil.Arbor.Depth.Landing (Cover Both affine rep)

structure Port (n:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B:F):Prop where
  good:Feasible 3 3 (n+3) z
  tint:Tint 3 3 2 z f
  ne:A≠B
  angle:∃r:F,r≠0 ∧ Landing.Cover z f A r

-- Generalized from TorusFiveArborLandingPort for arbitrary heights.
theorem Port.change (G:Port n z f A B) (N:A≠C₀):Port n z f A C₀:=
  ⟨G.good,G.tint,N,G.angle⟩


theorem one_pre (G:Port n z f A B) (X:x<27) (C:f x=A) (Y:y<27) (J:f y=A):
    (3:ℤ)^3∣z y-z x:=(G.tint.diff X Y).mp (C.trans J.symm)

theorem one_g_tint (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A):
    Tint 3 2 2 (child z i) (tint 3 3 z ∘ put i):=by
  intro x X y Y
  have E:=one_pre G (put_lt i X) (S _ X) (put_lt i Y) (S _ Y)
  obtain ⟨u,Q,R⟩:=tint_diff (p:=3) E
  have W:u ≡ (tint 3 3 z (put i y)).val - ((tint 3 3 z (put i x)).val:ℤ) [ZMOD (3:ℤ)]:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_eq_intCast_iff]
    simpa using R
  rw [dy G.good.lip] at Q
  norm_num at Q
  have K:child z i y-child z i x=3^2*u:=by norm_num;omega
  rw [K,pow_succ]
  exact W.mul_left'

theorem one_equal_g (G:Port n z f A B) (X:x<27) (C:f x=A) (Y:y<27) (J:f y=A)
    (E:tint 3 3 z y=tint 3 3 z x):(3:ℤ)^4∣z y-z x:=
  equal_tint (one_pre G X C Y J) E



theorem one_image_le (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (N:l≠i) (X:x<9) (C:f (put l x)=B) (R:r≠0) (E:A-B=r*(i-l))
    (Q:U⊆range 9)
    (V:∀u∈U,∀v∈U,tint 3 3 z (put i v)-tint 3 3 z (put i u)=r*((v:F)-u)):
    U.card≤3:=by
  by_cases Z:U.Nonempty
  · obtain ⟨u,F₁⟩:=Z
    have H:=mem_range.mp (Q F₁)
    obtain ⟨K,L⟩:=aim G.tint (I:=i) (L:=l) H X (S _ H) C E N
    have D:U.image (put i)⊆range 27:=by
      intro v W
      obtain ⟨y,Y,rfl⟩:=mem_image.mp W
      exact mem_range.mpr (put_lt (a:=2) i (mem_range.mp (Q Y)))
    rw [←card_image_of_injective U (put_injective i)]
    apply projection G.good.free (put_lt l X) K R L (by decide:1<3) (by decide) D
    intro v W
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    exact Sector.transfer G.good.lip i ⟨by simp,line_match (one_g_tint G S) H
      (mem_range.mp (Q Y)) (V u F₁ y Y)⟩
  rw [not_nonempty_iff_eq_empty.mp Z]
  decide

theorem one_projected (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (N:l≠i) (X:x<9) (C:f (put l x)=B) (R:r≠0) (E:A-B=r*(i-l)) (h:F):
    let g:=tint 3 3 z ∘ put i
    groupSize 3 1 (g ∘ put (0:F)) h+groupSize 3 1 (g ∘ put (1:F)) (h+r)+
      groupSize 3 1 (g ∘ put (2:F)) (h-r)≤3:=by
  intro g
  have K:groupSize 3 2 (fun x:ℕ=>g x-r*x) h≤3:=by
    apply one_image_le G S N X C R E (filter_subset _ _)
    intro u U v V
    have P:=sub_eq_iff_eq_add.mp (mem_filter.mp U).2
    have Q:=sub_eq_iff_eq_add.mp (mem_filter.mp V).2
    change g v-g u=r*((v:F)-u)
    rw [P,Q];ring
  rw [row_sum (i:=0) 1 _ _ (by decide:(0:F)≠1),zero_add,show (0:F)-1=2 by decide,
    slope_size,slope_size,slope_size,mul_zero,add_zero,mul_one,
    show h+r*2=h-r from by rw [show (2:F)= -1 by decide];ring,←add_assoc] at K
  exact K

-- Generalized from TorusFiveArborLandingShape for arbitrary heights.
theorem one_classify (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A)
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

-- Generalized from TorusFiveArborLandingShape for arbitrary heights.
theorem one_blocked (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A)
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

theorem one_dim (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A)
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

end Torus.Pencil.Arbor.Depth.BranchRay.Flood
