import TorusFiveArborBranchRayMeshException
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}

structure Local (z:ℕ→ℤ) (f:ℕ→F) (A B:F):Prop where
  good:Feasible 3 3 11 z
  tint:Tint 3 3 2 z f
  ne:A≠B
  binary:Binary 3 f A B

theorem weak_node (G:Node 3 z f A B) (l:F):
    Local (child z l) (f ∘ put l) A B:=
  ⟨G.good.restrict _,G.tint.down G.good.lip _,G.ne,G.binary.down _⟩

theorem tint_child (z:ℕ→ℤ) (i:F) (d x:ℕ):
    tint 3 d (child z i) x=tint 3 (d+1) z (put i x):=by
  simp only [tint,child,pow_succ',Int.ediv_ediv_of_nonneg (by decide:(0:ℤ)≤↑(3:ℕ))]

theorem pre (G:Local z f A B) (X:x<27) (C:f x=A) (Y:y<27) (J:f y=A):
    (3:ℤ)^3∣z y-z x:=(G.tint.diff X Y).mp (C.trans J.symm)

theorem g_tint (G:Local z f A B) (S:Solid 3 2 (f ∘ put i) A):
    Tint 3 2 2 (child z i) (tint 3 3 z ∘ put i):=by
  intro x X y Y
  have E:=pre G (put_lt i X) (S _ X) (put_lt i Y) (S _ Y)
  obtain ⟨u,Q,R⟩:=tint_diff (p:=3) E
  have W:u ≡ (tint 3 3 z (put i y)).val - ((tint 3 3 z (put i x)).val:ℤ) [ZMOD (3:ℤ)]:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_eq_intCast_iff]
    simpa using R
  rw [dy G.good.lip] at Q
  norm_num at Q
  have K:child z i y-child z i x=3^2*u:=by norm_num;omega
  rw [K,pow_succ]
  exact W.mul_left'

theorem equal_g (G:Local z f A B) (X:x<27) (C:f x=A) (Y:y<27) (J:f y=A)
    (E:tint 3 3 z y=tint 3 3 z x):(3:ℤ)^4∣z y-z x:=
  equal_tint (pre G X C Y J) E

theorem image_le (G:Local z f A B) (S:Solid 3 2 (f ∘ put i) A)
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

theorem projected (G:Local z f A B) (S:Solid 3 2 (f ∘ put i) A)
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

theorem classify (G:Local z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (N:l≠i) (X:x<9) (C:f (put l x)=B):∃a b e,Shape z i a b e:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.ne) (sub_ne_zero.mpr N.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N.symm)).symm
  have H:=G.good.restrict i
  have T:=g_tint G S
  choose a b e D W using fun j:F=>trio_pair (H.restrict j) (T.down H.lip j)
  have F₁:=Pure.finite (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) r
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
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
