import TorusFiveArborMixFirst
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {E:Finset (ZMod p×ZMod p)}

theorem basic (J:E⊆V×ˢV)
    (H:∀i∈E,slope D y i.2=α*slope D y i.1):E.card≤(E.image Prod.fst).card*2:=by
  rw [card_eq_sum_card_fiberwise (s:=E) (t:=E.image Prod.fst) (f:=Prod.fst)
    (fun _ I=>mem_image_of_mem _ I),←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x _
  let S:=E.filter (fun i=>i.1=x)
  have L:Set.InjOn (Prod.snd:F×F→F) ↑S:=by
    intro i I j K Q
    exact Prod.ext ((mem_filter.mp I).2.trans (mem_filter.mp K).2.symm) Q
  change S.card≤2
  rw [←card_image_of_injOn L]
  apply le_trans _ (fiber D y (α*slope D y x) V)
  apply card_le_card
  intro z Z
  obtain ⟨i,I,rfl⟩:=mem_image.mp Z
  obtain ⟨T,M⟩:=mem_filter.mp I
  exact mem_filter.mpr ⟨(mem_product.mp (J T)).2,by rw [H i T,M]⟩

theorem repeated (J:E⊆V×ˢV)
    (H:∀i∈E,slope D y i.2=slope D y i.1):E.card≤V.card*2:=by
  refine (basic (α:=1) J (D:=D) (y:=y) (by simpa using H)).trans
    (Nat.mul_le_mul_right _ (card_le_card ?_))
  intro x X
  obtain ⟨i,I,rfl⟩:=mem_image.mp X
  exact (mem_product.mp (J I)).1

theorem twelve (P:2<p) (N:delta D y≠0) (B:α≠1)
    (U:∀x∈V,x≠y) (L:∀x∈V,slope D y x≠0)
    (J:E⊆V×ˢV) (H:∀i∈E,changeOf D y i=(α,β)):E.card≤12:=by
  have K (i:F×F) (I:i∈E):α≠0 ∧ slope D y i.2=α*slope D y i.1 ∧
      offset D y i.2=α*offset D y i.1+β:=by
    obtain ⟨G,T⟩:=mem_product.mp (J I)
    exact specification (L _ G) (L _ T) (H i I)
  rcases E.eq_empty_or_nonempty with R|⟨j,M⟩
  · simp [R]
  refine (basic J (fun i I=>(K i I).2.1)).trans (Nat.mul_le_mul_right 2
    (first (β:=β) P N (K j M).1 B ?_ ?_))
  · intro x X
    obtain ⟨i,I,rfl⟩:=mem_image.mp X
    exact U _ (mem_product.mp (J I)).1
  intro x X
  obtain ⟨i,I,rfl⟩:=mem_image.mp X
  exact ⟨i.2,U _ (mem_product.mp (J I)).2,(K i I).2⟩

#print axioms repeated
#print axioms twelve

end
end Torus.Mirror.Spin.Mixing
