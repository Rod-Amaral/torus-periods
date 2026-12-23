import TorusFiveStripRigid
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (S : Sheet q p f)

theorem Sheet.concentrate (h : Grid q p f) (ne : q≠p) :
    ∃ V : Finset I, (q-2)*p ≤ V.card ∧
      ∀ i∈V, low q (f i)=S.u ∧ low p (f i)=S.z := by
  let A := univ.filter (fun i => S.tag i=S.z)
  have size : q-2 ≤ A.card := by
    have cnt : A.card+S.out.card=q :=
      (card_filter_add_card_filter_not (s:=univ) (fun i => S.tag i=S.z)).trans
        (by rw [card_univ,ZMod.card])
    have := S.rigid h ne
    omega
  let V := (A ×ˢ (univ : Finset P)).image (fun i => S.key i.1 i.2)
  refine ⟨V,?_,?_⟩
  · rw [show V.card=A.card*p by
      unfold V
      rw [card_image_of_injective _ S.inj,card_product,card_univ,ZMod.card]]
    exact Nat.mul_le_mul_right _ size
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  exact ⟨S.y _ _,(S.val _ _).trans (mem_filter.mp (mem_product.mp hw).1).2⟩

theorem Grid.large (h : Grid q p f) (lt : q<p) (near : p<2*q) :
    ∃ (V : Finset I) (u : Q) (z : P), (q-2)*p ≤ V.card ∧
      ∀ i∈V, low q (f i)=u ∧ low p (f i)=z := by
  rcases h.choice lt near with w|w
  · obtain ⟨T⟩ := h.sheet w
    obtain ⟨V,size,data⟩ := T.concentrate h lt.ne
    exact ⟨V,_,_,size,data⟩
  obtain ⟨T⟩ := h.swap.sheet w
  obtain ⟨V,size,data⟩ := T.concentrate h.swap lt.ne'
  have le : (q-2)*p≤(p-2)*q := by
    rw [Nat.sub_mul,Nat.sub_mul,mul_comm q]
    omega
  exact ⟨V,T.z,T.u,le.trans size,fun i hi => (data i hi).symm⟩

#print axioms Grid.large
end Torus.Strips
