import TorusFiveArborBranchRayPureIsolate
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
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}

theorem quiet_trio (G:Node 2 z f A B)
    (Q:Beyond 3 2 f l A) (N:Beyond 3 1 (f ∘ put l) h A)
    (S:Solid 3 1 ((f ∘ put l) ∘ put h) A):Silent 3 0 6 (child (child z l) h):=by
  have H:=G.good.restrict l
  have T:=G.tint.down G.good.lip l
  have L:=H.restrict h
  have U:=T.down H.lip h
  have P:Prefix 3 1 1 (child (child z l) h):=
    fun x X y Y=>(U.diff X Y).mp ((S _ X).trans (S _ Y).symm)
  have W:=quiet_prefix L.lip P
  have O:=(G.opened.step G.good G.tint Q).step H T N
  apply spareChain L
  intro d K
  by_cases J:d=0
  · subst d
    refine ⟨1,one_ne_zero,fun x X=>?_⟩
    rw [W _ X 1 (mem_units.mpr one_ne_zero)]
    decide
  exact (O _ (by omega) K).fill S

theorem frozen_trio (G:Node 2 z f A B)
    (Q:Beyond 3 2 f l A) (N:Beyond 3 1 (f ∘ put l) h A)
    (S:Solid 3 1 ((f ∘ put l) ∘ put h) A) (o e:F):
    (3:ℤ)^5∣z (pos l h o)-z (pos l h e):=by
  have H:=(G.good.restrict l).restrict h
  have W:=(quiet_trio G Q N S).decide_more (by decide) H 0 e.val e.val_lt o.val o.val_lt (by simp)
  rw [pos,pos,dy G.good.lip,dy (Lip.sub G.good.lip l)]
  norm_num at W ⊢
  omega

theorem finished (G:Node 2 z f A B)
    (Q:Beyond 3 2 f l A) (N:Beyond 3 1 (f ∘ put l) h A)
    (S:Solid 3 1 ((f ∘ put l) ∘ put h) A) (o:F):
    Complete 1 3 z (pos l h o):=by
  refine ⟨univ.image (pos l h),?_,?_,?_⟩
  · intro y Y
    obtain ⟨k,_,rfl⟩:=mem_image.mp Y
    exact mem_range.mpr (pos_lt _ _ _)
  · have K:Function.Injective (pos l h):=fun _ _ H=>((pos_eq _ _ _ _ _).mp H).2
    rw [card_image_of_injective _ K,card_univ,ZMod.card]
    decide
  intro y Y
  obtain ⟨k,_,rfl⟩:=mem_image.mp Y
  exact ⟨(pos_iff _ _ _ _ _).mpr rfl,frozen_trio G Q N S k o⟩

def Out (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀r:F,r≠0 → ∀x<3^3,f x=A → ∃q:ℕ,(q:F)=r ∧ Bound 3 3 3 q 2 z x
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
