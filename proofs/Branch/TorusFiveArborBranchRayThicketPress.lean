import TorusFiveArborBranchRayThicketField
namespace Torus.Pencil.Arbor.Depth.BranchRay.Thicket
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
open Torus.Pencil.Arbor.Depth.BranchRay.Fern


theorem Field.press (G:Field (a+1) d z f A r) (P:PartialPrefix 3 (a+2) d z f A)
    (I:i≠l) (Y:C-B=r*(l-i))
    (W:Quorum.Pack a (f ∘ put i) A 1 N) (V₁:Quorum.Pack a (f ∘ put l) A 1 M)
    (X:∀x<3^(a+1),f (put i x)=A → tint 3 d z (put i x)=B)
    (X₁:∀x<3^(a+1),f (put l x)=A → tint 3 d z (put l x)=C):N+M≤3^a:=by
  obtain ⟨U,rfl,F₁,E⟩:=W
  obtain ⟨V,rfl,F₂,E₁⟩:=V₁
  let S:=U.image (put i) ∪ V.image (put l)
  have D:Disjoint (U.image (put i)) (V.image (put l)):=by
    apply disjoint_left.mpr
    intro w W₁ M₁
    obtain ⟨x,_,rfl⟩:=mem_image.mp W₁
    obtain ⟨y,_,K⟩:=mem_image.mp M₁
    exact I (by simpa only [put_cast] using congrArg (fun x:ℕ=>(x:F)) K.symm)
  have Q (x:ℕ) (Q₁:x∈S):Mark (a+1) f A 1 x ∧ tint 3 d z x-B=r*((x:F)-i):=by
    rcases mem_union.mp Q₁ with Q₁|Q₁
    · obtain ⟨y,L,rfl⟩:=mem_image.mp Q₁
      exact ⟨(F₁ _ L).lift,by rw [X _ (F₁ _ L).1 (F₁ _ L).2.1,put_cast];ring⟩
    obtain ⟨y,L,rfl⟩:=mem_image.mp Q₁
    exact ⟨(F₂ _ L).lift,by rw [X₁ _ (F₂ _ L).1 (F₂ _ L).2.1,put_cast];exact Y⟩
  rw [←card_image_of_injective U (put_injective i),←card_image_of_injective V (put_injective l),
    ←card_union_of_disjoint D,show 3^a=3^(a+1-(0+1)) from by simp]
  apply G 0 (by omega) S (fun x X₂=>(Q x X₂).1)
  · intro x B₁ y B₂ T
    rcases mem_union.mp B₁ with B₁|B₁ <;>rcases mem_union.mp B₂ with B₂|B₂ <;>
      obtain ⟨u,R,rfl⟩:=mem_image.mp B₁ <;> obtain ⟨v,R₁,rfl⟩:=mem_image.mp B₂
    · exact congrArg _ (E u R v R₁ (one_less T))
    · exact (I (same_put T).symm).elim
    · exact (I (same_put T)).elim
    exact congrArg _ (E₁ u R v R₁ (one_less T))
  intro x B₁ y B₂
  have K:=Q x B₁
  have L:=Q y B₂
  refine ⟨by simp,?_⟩
  apply tint_match (d:=d) (j:=0)
    (by rw [zero_add];exact P _ K.1.1 K.1.2.1 _ L.1.1 L.1.2.1) (by rw [pow_zero,one_mul])
  simp only [zero_add,Int.cast_sub,Int.cast_natCast]
  linear_combination L.2-K.2

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
