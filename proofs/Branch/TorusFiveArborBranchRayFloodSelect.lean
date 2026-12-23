import TorusFiveArborBranchRayFloodQuiet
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

-- Generalized from TorusFiveArborLandingShape for arbitrary heights.
theorem one_unequal (G:Port n z f A B) (S:Solid 3 2 (f ∘ put i) A)
    (M:¬Prefix 3 2 3 (child z i)) (D:Shape z i U₀ V E₀):U₀≠V:=by
  intro F₁
  subst V
  have T:=one_g_tint G S
  have K:Solid 3 2 (tint 3 3 z ∘ put i) U₀:=by
    intro y Y
    obtain ⟨j,w,W,rfl⟩:=breakdown Y
    have L:=D.value j (w:F)
    simpa [dot,pos,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using W:w<3)] using L
  have P:Prefix 3 2 3 (child z i):=
    fun x X y Y=>(T.diff X Y).mp ((K _ X).trans (K _ Y).symm)
  exact M P

-- Generalized from TorusFiveArborLandingReject for arbitrary heights.
theorem binary_reject (G:Port n z f A B) (BB:Landing.Both z f A) (VB:Binary 3 f A B)
    (S:Solid 3 2 (f ∘ put i) A) (M:¬Prefix 3 2 3 (child z i)) (N:l≠i) (X:x<9) (C:f (put l x)=B):False:=by
  obtain ⟨a,b,e,D⟩:=one_classify G S N X C
  have J:=one_unequal G S M D
  obtain ⟨h,H,L⟩:=(show ∀u v:F,∃h:F,h≠u ∧ h≠v by decide) i l
  have Q:Beyond 3 2 f l A:=by
    by_contra K
    unfold Beyond at K
    push Not at K
    exact one_isolated G BB S D J N X C H (fun y Y=>K h L y Y)
  exact (one_small G BB S D J N X C N).not_ge (one_majority G VB S D J N X C BB.out Q)

-- Generalized from TorusFiveArborLandingStrong for arbitrary heights.
theorem exclude (G:Port n z f A B) (BB:Landing.Both z f A)
    (S:Solid 3 2 (f ∘ put i) A) (D:¬Solid 3 3 f A):Prefix 3 2 3 (child z i):=by
  by_contra M
  by_cases L:∀u:F,0<groupSize 3 3 f u
  · obtain ⟨h,H,W⟩:=Bower.twin G.good G.tint S L
    obtain ⟨l,N,_,x,X,C⟩:=Bower.third_witness S W (L B) G.ne
    obtain ⟨a,b,e,D'⟩:=one_classify G S N X C
    have J:=one_unequal G S M D'
    exact one_isolated G BB S D' J N X C H W
  push Not at L
  obtain ⟨u,U⟩:=L
  have K (x:ℕ) (X:x<3^3):f x≠u:=by
    intro E
    have P:0<groupSize 3 3 f u:=card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,E⟩⟩
    omega
  unfold Solid at D
  push Not at D
  obtain ⟨y,Y,P⟩:=D
  have V:Binary 3 f A (f y):=by
    intro w W
    exact (show ∀u a b c:F,a≠u → b≠u → c≠u → b≠a → c=a ∨ c=b by decide)
      u A _ _ (by rw [←S 0 (by decide)];exact K _ (put_lt i (by decide:0<3^2))) (K y Y) (K w W) P
  obtain ⟨l,x,X,rfl⟩:=breakdown Y
  have N:l≠i:=by rintro rfl;exact P (S _ X)
  exact binary_reject (G.change P.symm) BB V S M N X rfl

open Torus.Pencil.Arbor.Depth.Jetty
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal

-- Generalized from TorusFiveArborLandingView for arbitrary heights.
theorem draw (H:Feasible 3 4 n z) (T:Tint 3 4 3 z f)
    (R:r≠0) (L:l≠i) (Y:y<3^3) (B₁:A-f (put l y)=r*(i-l)):
    Landing.Cover (child z i) (f ∘ put i) A r:=by
  intro x X C j J U S V
  have Z:U.image (put i)⊆range (3^4):=by
    intro w E
    obtain ⟨v,Y₀,rfl⟩:=mem_image.mp E
    exact mem_range.mpr (put_lt i (mem_range.mp (S Y₀)))
  have F₁:∀w∈U.image (put i),(3:ℤ)^(j+1)∣(w:ℤ)-put i x ∧
      matchAt 3 3 (j+1) r ((w:ℤ)-put i x) (z w-z (put i x)):=by
    intro w E
    obtain ⟨v,Y₀,rfl⟩:=mem_image.mp E
    exact transfer H.lip i (V v Y₀)
  rw [←card_image_of_injective U (put_injective i),
    show 3-(j+1)=4-(j+1+1) by omega]
  obtain ⟨E,A₁⟩:=Sector.aim T X Y (I:=i) (L:=l) C rfl B₁ L
  exact projection H.free (put_lt l Y) E R A₁ (by omega) (by omega) Z F₁

-- Generalized from TorusFiveArborLandingView for arbitrary heights.
theorem double_view (H:Feasible 3 4 n z) (T:Tint 3 4 3 z f) (Q:busy (matrix f 3) i A):
    Landing.Both (child z i) (f ∘ put i) A:=by
  refine ⟨?_,?_,?_⟩
  · intro r R
    obtain ⟨l,L,y,Y,E⟩:=Pillar.access Q r R
    exact draw H T R L Y E
  · intro r R x X C
    have V:=Peak.limit H T R (i:=i) X C
    have K:=Peak.positive (M:=matrix f 3) (i:=i) (A:=A) Q R
    norm_num only [Nat.reducePow,Nat.reduceAdd] at V ⊢
    omega
  intro r R x X C
  obtain ⟨l,L,y,Y,E⟩:=Pillar.access Q r R
  obtain ⟨K,P⟩:=Sector.aim T (I:=i) (L:=l) X Y C rfl E L
  obtain ⟨q,_,U,F₁⟩:=Sector.extend K P (by decide:0<4)
  exact ⟨q,U,anchor_limit H (put_lt l Y) K (by rw [U];exact R) F₁⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Flood
