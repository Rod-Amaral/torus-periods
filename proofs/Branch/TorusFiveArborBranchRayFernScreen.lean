import TorusFiveArborBranchRayFernTrace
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


def Screened (m d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A r:F):Prop:=
  ∀U:Finset ℕ,(∀u∈U,u<3^(m+1) ∧ f u=A) →
    (∀u∈U,∀v∈U,tint 3 d z v-tint 3 d z u=r*((v:F)-u)) → U.card≤3^m

theorem screen {σ:ℕ→ℕ} {Z:ℕ→ℤ}
    (H:Feasible 3 (a+(m+1)+1) n z) (T:Tint 3 (a+(m+1)+1) d z f)
    (I:i≠l) (R:r≠0) (E:A-B=r*(i-l))
    (X:x<3^(a+(m+1))) (C:f (put l x)=B)
    (L:Reciprocal.Block 3 a (m+1) σ (child z i) Z)
    (P:PartialPrefix 3 (m+1) d Z (f ∘ put i ∘ σ) A):
    Screened m d Z (f ∘ put i ∘ σ) A r:=by
  intro U Q V
  have K:=L.prepend H.lip
  let ψ:=put i ∘ σ
  have M:Set.InjOn ψ (↑U):=by
    intro u U₀ v V₀ D
    have D₁:=K.dx u (Q _ U₀).1 v (Q _ V₀).1
    change put i (σ u)=put i (σ v) at D
    simp only [Function.comp_apply,D,sub_self] at D₁
    have D₂:=(mul_eq_zero.mp D₁.symm).resolve_left (by positivity)
    exact Nat.cast_injective (sub_eq_zero.mp D₂).symm
  by_cases W:U.Nonempty
  · obtain ⟨u,F₀⟩:=W
    obtain ⟨N,O⟩:=Sector.aim T (I:=i) (L:=l) (L.bound u (Q u F₀).1) X (Q u F₀).2 C E I.symm
    have J:U.image ψ⊆range (3^(a+(m+1)+1)):=by
      intro v W₁
      obtain ⟨y,Y,rfl⟩:=mem_image.mp W₁
      exact mem_range.mpr (put_lt i (L.bound _ (Q y Y).1))
    rw [←card_image_of_injOn M]
    have J₀:a+(m+1)+1-(a+1+1)=m:=by omega
    apply le_trans _ (le_of_eq (congrArg (fun m:ℕ=>3^m) J₀))
    apply Sector.projection H.free (put_lt l X) N R O (by omega:a+1<a+(m+1)+1) (by omega) J
    intro w W₁
    obtain ⟨v,Y,rfl⟩:=mem_image.mp W₁
    have U₁:=(Q u F₀).1
    have V₁:=(Q v Y).1
    change (↑(3:ℕ):ℤ)^(a+1)∣((put i ∘ σ) v:ℤ)-(put i ∘ σ) u ∧
      matchAt 3 d (a+1) r (((put i ∘ σ) v:ℤ)-(put i ∘ σ) u) (z ((put i ∘ σ) v)-z ((put i ∘ σ) u))
    rw [K.dx _ U₁ _ V₁,K.dy _ U₁ _ V₁]
    refine ⟨dvd_mul_right _ _,?_⟩
    have D:matchAt 3 d 0 r ((v:ℤ)-u) (Z v-Z u):=by
      apply tint_match (d:=d) (j:=0)
        (by rw [zero_add];exact P _ U₁ (Q u F₀).2 _ V₁ (Q v Y).2) (by rw [pow_zero,one_mul])
      simpa using V _ F₀ _ Y
    unfold matchAt at D ⊢
    rw [show a+1+1+d=a+1+(0+1+d) by omega,pow_add,mul_left_comm _ ((↑(3:ℕ):ℤ)^(a+1))]
    exact D.mul_left'
  rw [not_nonempty_iff_eq_empty.mp W,card_empty];exact Nat.zero_le _

theorem Screened.add (W:Screened m d z f A r) (I:i≠l) (Y:C-B=r*(l-i)):
    stripe m f (tint 3 d z) A i B+stripe m f (tint 3 d z) A l C≤3^m:=by
  let g:=tint 3 d z
  let U:=band m f g A i B ∪ band m f g A l C
  have E:Disjoint (band m f g A i B) (band m f g A l C):=by
    apply disjoint_left.mpr
    intro x X Y₁
    exact I ((pocket_info (mem_filter.mp X).1).2.2.symm.trans (pocket_info (mem_filter.mp Y₁).1).2.2)
  have D (x:ℕ) (X:x∈U):x<3^(m+1) ∧ f x=A ∧ g x-B=r*((x:F)-i):=by
    rcases mem_union.mp X with P|P
    · obtain ⟨P₀,P₁⟩:=mem_filter.mp P
      obtain ⟨P₂,P₃,P₄⟩:=pocket_info P₀
      exact ⟨P₂,P₃,by rw [P₁,P₄];ring⟩
    obtain ⟨P₀,P₁⟩:=mem_filter.mp P
    obtain ⟨P₂,P₃,P₄⟩:=pocket_info P₀
    exact ⟨P₂,P₃,by rw [P₁,P₄];exact Y⟩
  rw [stripe,stripe,←card_union_of_disjoint E]
  apply W U (fun x X=>⟨(D x X).1,(D x X).2.1⟩)
  intro x X y Y₁
  change g y-g x=r*((y:F)-x)
  linear_combination (D y Y₁).2.2-(D x X).2.2

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
