import TorusFiveArborBranchRayApexProject
namespace Torus.Pencil.Arbor.Depth.BranchRay.Apex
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

structure Surface (v:ℕ→ℤ) (r:F):Prop where
  good:Feasible 3 3 10 v
  pre:Prefix 3 3 3 v
  sign:r≠0
  edge:∀q:F,q≠0 → ∀x<27,load 3 3 q v x<9
  room:∀d:ℕ,1<d→d<5→∀h:F,Room 3 1 d (child v h)
  project:∀q:F,q≠0 → ∀d:ℕ,d=3 ∨ d=2 ∧ q=r → ∀(x:ℕ),x<27 → ∀j<3,∀U:Finset ℕ,U⊆range 27 →
    (∀w∈U,(3:ℤ)^j∣(w:ℤ)-x ∧ matchAt 3 d j q ((w:ℤ)-x) (v w-v x)) →
    U.card≤3^(3-(j+1))

theorem Block.surface (G:Block z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)):
    Surface (lower z i) r:=by
  refine ⟨G.good,G.pre,R,fun _ Q _ Y=>G.edge Q Y,fun _ K W=>G.opened K W,?_⟩
  intro q Q d D y Y j J U S V
  apply G.project _ Q Y J S V
  rcases D with D|⟨D,rfl⟩
  · exact Or.inl D
  exact Or.inr ⟨D,E⟩


theorem g_tint (G:Surface z ι) (i:F):
    Tint 3 2 2 (child z i) (tint 3 3 z ∘ put i):=by
  intro x X y Y
  have E:=G.pre _ (put_lt i X) _ (put_lt i Y)
  obtain ⟨u,Q,R⟩:=tint_diff (p:=3) E
  have W:u ≡ (tint 3 3 z (put i y)).val - ((tint 3 3 z (put i x)).val:ℤ) [ZMOD (3:ℤ)]:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_eq_intCast_iff]
    simpa using R
  rw [dy G.good.lip] at Q
  norm_num at Q
  have K:child z i y-child z i x=3^2*u:=by norm_num;omega
  rw [K,pow_succ]
  exact W.mul_left'

theorem image_le (G:Surface z r) (i:F)
    (Q:U⊆range 9)
    (V:∀u∈U,∀v∈U,tint 3 3 z (put i v)-tint 3 3 z (put i u)=r*((v:F)-u)):
    U.card≤3:=by
  by_cases Z:U.Nonempty
  · obtain ⟨u,F₁⟩:=Z
    have H:=mem_range.mp (Q F₁)
    have D:U.image (put i)⊆range 27:=by
      intro v W
      obtain ⟨y,Y,rfl⟩:=mem_image.mp W
      exact mem_range.mpr (put_lt (a:=2) i (mem_range.mp (Q Y)))
    rw [←card_image_of_injective U (put_injective i)]
    apply G.project r G.sign 2 (Or.inr ⟨rfl,rfl⟩) _ (put_lt (a:=2) i H) 1 (by decide) _ D
    intro v W
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    exact Sector.transfer G.good.lip i ⟨by simp,line_match (g_tint G i) H
      (mem_range.mp (Q Y)) (V u F₁ y Y)⟩
  rw [not_nonempty_iff_eq_empty.mp Z]
  decide

theorem projected (G:Surface z r) (i:F) (h:F):
    let g:=tint 3 3 z ∘ put i
    groupSize 3 1 (g ∘ put (0:F)) h+groupSize 3 1 (g ∘ put (1:F)) (h+r)+
      groupSize 3 1 (g ∘ put (2:F)) (h-r)≤3:=by
  intro g
  have K:groupSize 3 2 (fun x:ℕ=>g x-r*x) h≤3:=by
    apply image_le G i (filter_subset _ _)
    intro u U v V
    have P:=sub_eq_iff_eq_add.mp (mem_filter.mp U).2
    have Q:=sub_eq_iff_eq_add.mp (mem_filter.mp V).2
    change g v-g u=r*((v:F)-u)
    rw [P,Q];ring
  rw [row_sum (i:=0) 1 _ _ (by decide:(0:F)≠1),zero_add,show (0:F)-1=2 by decide,
    slope_size,slope_size,slope_size,mul_zero,add_zero,mul_one,
    show h+r*2=h-r from by rw [show (2:F)= -1 by decide];ring,←add_assoc] at K
  exact K

theorem classify (G:Surface z r) (i:F):∃a b e,Shape z i a b e:=by
  have R:=G.sign
  have H:=G.good.restrict i
  have T:=g_tint G i
  choose a b e D W using fun j:F=>trio_pair (H.restrict j) (T.down H.lip j)
  have F₁:=finite (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) r
  rw [tri_eta,tri_eta] at F₁
  have P:∀v:F,count (a 0) (b 0) v+count (a 1) (b 1) (v+r)+count (a 2) (b 2) (v-r)≤3:=by
    intro v
    rw [←W,←W,←W]
    exact projected G i v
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
end Torus.Pencil.Arbor.Depth.BranchRay.Apex
