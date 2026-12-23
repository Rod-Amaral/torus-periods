import TorusFiveStripPair
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}

omit [Fact p.Prime] [Fintype I] in
theorem representatives (q : ℕ) [Fact q.Prime] (f : I→Point) (V : Finset I) :
    ∃ R : Finset I, R ⊆ V ∧ R.card≤q*q ∧
      ∀ i∈V, ∃ j∈R, cell q (f i)=cell q (f j) := by
  let C := V.image (fun i => cell q (f i))
  have pre (v : C) : ∃ j∈V, cell q (f j)=(v:XY q) := mem_image.mp v.property
  choose g gv gc using pre
  refine ⟨univ.image g,?_,?_,?_⟩
  · intro j hj
    obtain ⟨w,_,rfl⟩ := mem_image.mp hj
    exact gv w
  · apply card_image_le.trans
    rw [card_univ,Fintype.card_coe]
    have b := card_le_univ C
    simpa only [XY,Fintype.card_prod,ZMod.card] using b
  intro i hi
  let w : C := ⟨cell q (f i),mem_image_of_mem _ hi⟩
  exact ⟨_,mem_image_of_mem g (mem_univ w),(gc w).symm⟩

theorem Family.many_sparse (a : Family f V u z) (h : Grid q p f) :
    V.card ≤ q*q+(sparse p f V).card := by
  obtain ⟨R,sub,sz,cover⟩ := representatives q f V
  let U := V \ R
  have iv (i : U) : i.val∈V := (mem_sdiff.mp i.property).1
  have ni (i : U) : i.val∉R := (mem_sdiff.mp i.property).2
  choose j jr same using fun i : U => cover _ (iv i)
  have ne (i : U) : i.val≠j i := fun e => ni i (e.symm ▸ jr i)
  choose L li lj using fun i => a.meet h (iv i) (sub (jr i)) (same i) (ne i)
  have only (i) := a.exclusive h (li i) (lj i) (same i) (ne i)
  have inj : Function.Injective L := by
    intro i k eq
    have mem : i.val∈stripe f V (L k) := eq ▸ li i
    have e := only k mem
    rw [mem_insert,mem_singleton] at e
    exact Subtype.ext (e.resolve_right (fun g => ni i (g.symm ▸ jr k)))
  have inc : univ.image L ⊆ sparse p f V := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact mem_filter.mpr ⟨mem_univ _,(card_le_card (only i)).trans card_le_two⟩
  have le := card_le_card inc
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,
    show U=V \ R from rfl,card_sdiff_of_subset sub] at le
  omega

theorem Family.plane_bound (a : Family f V u z) (h : Grid q p f) :
    (V.card-q*q)*(q-1)+p*V.card ≤ p*p*(q+1) := by
  have g : V.card-q*q ≤ (sparse p f V).card := by have := a.many_sparse h; omega
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ g) _).trans (a.budget h)

#print axioms Family.plane_bound
end Torus.Strips
