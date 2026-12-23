import TorusFiveArborBranchRayPureBag
namespace Torus.Pencil.Arbor.Depth.BranchRay.Pure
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

theorem line_match (T:Tint 3 m d z f) (X:x<3^m) (Y:y<3^m)
    (Q:f y-f x=r*((y:F)-x)):matchAt 3 d 0 r ((y:ℤ)-x) (z y-z x):=by
  rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc]
  apply (T _ X _ Y).trans
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simpa using Q

theorem image_le (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A)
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
    exact Sector.transfer G.good.lip i ⟨by simp,line_match (g_tint G S) H
      (mem_range.mp (Q Y)) (V u F₁ y Y)⟩
  rw [not_nonempty_iff_eq_empty.mp Z]
  decide

theorem slope_size (f:ℕ→F) (A r i:F):
    groupSize 3 1 ((fun x:ℕ=>f x-r*x) ∘ put i) A=groupSize 3 1 (f ∘ put i) (A+r*i):=by
  unfold groupSize
  simp only [Function.comp_apply,put_cast,sub_eq_iff_eq_add]

theorem projected (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (N:l≠i) (X:x<9) (C:f (put l x)=B) (R:r≠0) (E:A-B=r*(i-l)) (h:F):
    let g:=tint 3 3 z ∘ put i
    groupSize 3 1 (g ∘ put (0:F)) h+groupSize 3 1 (g ∘ put (1:F)) (h+r)+
      groupSize 3 1 (g ∘ put (2:F)) (h-r)≤3:=by
  intro g
  have K:groupSize 3 2 (fun x:ℕ=>g x-r*x) h≤3:=by
    apply image_le G S N X C R E (filter_subset _ _)
    intro u U v V
    have P:=sub_eq_iff_eq_add.mp (mem_filter.mp U).2
    have Q:=sub_eq_iff_eq_add.mp (mem_filter.mp V).2
    change g v-g u=r*((v:F)-u)
    rw [P,Q];ring
  rw [row_sum (i:=0) 1 _ _ (by decide:(0:F)≠1),zero_add,show (0:F)-1=2 by decide,
    slope_size,slope_size,slope_size,mul_zero,add_zero,mul_one,
    show h+r*2=h-r from by rw [show (2:F)= -1 by decide];ring,←add_assoc] at K
  exact K

structure Shape (z:ℕ→ℤ) (i a b:F) (e:F→F):Prop where
  value:∀j k:F,dot z i j k=if k=e j then b else a
  size:∀j t:F,groupSize 3 1 ((tint 3 3 z ∘ put i) ∘ put j) t=count a b t

theorem classify (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (N:l≠i) (X:x<9) (C:f (put l x)=B):∃a b e,Shape z i a b e:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.ne) (sub_ne_zero.mpr N.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N.symm)).symm
  have H:=G.good.restrict i
  have T:=g_tint G S
  choose a b e D W using fun j:F=>trio_pair (H.restrict j) (T.down H.lip j)
  have F₁:=finite (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) r
  rw [tri_eta,tri_eta] at F₁
  have P:∀v:F,count (a 0) (b 0) v+count (a 1) (b 1) (v+r)+count (a 2) (b 2) (v-r)≤3:=by
    intro v
    rw [←W,←W,←W]
    exact projected G S N X C R E v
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
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
