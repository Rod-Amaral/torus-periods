import TorusFiveArborRepairLift
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

def Covers (F:Finset (Event ι p)):Prop:=¬∃x,Avoids F x

/-- An irredundant cover. Removing any one member uncovers some assignment.
Every direction that changes membership in it affects at least p members. -/
structure Core (F:Finset (Event ι p)):Prop where
  cover:Covers F
  needed:∀G⊂F,∃x,Avoids G x
  distance:∀v,(touched F v).Nonempty → p≤(touched F v).card

theorem core_iff (H:∀S∈F,Affine S):Covers F ↔ ∃G⊆F,Core G:=by
  constructor
  · intro R
    let B:=F.powerset.filter Covers
    have I:F∈B:=mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),R⟩
    obtain ⟨G,T,Z⟩:=exists_min_image B Finset.card ⟨_,I⟩
    obtain ⟨A,C⟩:=mem_filter.mp T
    have L:=mem_powerset.mp A
    have M:∀V⊂G,∃x,Avoids V x:=by
      intro V J
      by_contra D
      exact (card_lt_card J).not_ge (Z V (mem_filter.mpr
        ⟨mem_powerset.mpr (J.1.trans L),D⟩))
    refine ⟨G,L,C,M,?_⟩
    intro v Q
    by_contra! U
    obtain ⟨S,E⟩:=Q
    have K:G \ touched G v ⊂ G:=by
      refine ⟨sdiff_subset,fun N=>?_⟩
      exact (mem_sdiff.mp (N (mem_filter.mp E).1)).2 E
    obtain ⟨x,X⟩:=M _ K
    obtain ⟨t,W⟩:=restore (fun _ B=>H _ (L B)) U X
    exact C ⟨_,W⟩
  rintro ⟨G,L,C⟩ ⟨x,X⟩
  exact C.cover ⟨x,fun _ T=>X _ (L T)⟩

theorem Core.witness (R:Core F) (Q:S∈F):
    ∃x∈S,∀T∈F,T≠S → x∉T:=by
  obtain ⟨x,X⟩:=R.needed _ (erase_ssubset Q)
  have V:∀T∈F,T≠S → x∉T:=fun _ K N=>X _ (mem_erase.mpr ⟨N,K⟩)
  refine ⟨x,?_,V⟩
  by_contra H
  apply R.cover
  refine ⟨x,?_⟩
  intro T K
  by_cases U:T=S
  · rwa [U]
  exact V _ K U

#print axioms core_iff
#print axioms Core.witness

end Repair

end Torus.Compression
