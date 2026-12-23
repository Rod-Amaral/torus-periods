import TorusFiveStripCases
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}

omit [Fact p.Prime] [Fintype I] in
theorem rep_image (q : ℕ) [Fact q.Prime] (f : I→Point) (V : Finset I) :
    ∃ R : Finset I, R ⊆ V ∧ R.card≤(V.image (fun i => cell q (f i))).card ∧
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
  intro i hi
  let w : C := ⟨cell q (f i),mem_image_of_mem _ hi⟩
  exact ⟨_,mem_image_of_mem g (mem_univ w),(gc w).symm⟩

theorem Family.sparse_image (a : Family f V u z) (h : Grid q p f) :
    V.card ≤ (V.image (fun i => cell q (f i))).card+(sparse p f V).card := by
  obtain ⟨R,sub,sz,cover⟩ := rep_image q f V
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

def holes (p : ℕ) [Fact p.Prime] (f : I→Point) (V : Finset I) : Finset (XY p) :=
  univ \ V.image (fun i => cell p (f i))

omit [Fintype I] in
theorem holes_card (p : ℕ) [Fact p.Prime] (f : I→Point) (V : Finset I) :
    (holes p f V).card + (V.image (fun i => cell p (f i))).card=p*p := by
  rw [holes,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  simp [XY,ZMod.card]

theorem Family.few_holes (a : Family f V u z) (h : Grid q p f) (lt : q<p)
    (big : (q-2)*p ≤ V.card) :
    (holes p f V).card + (q-2)*p ≤ p*p + 3*p := by
  have b : Family f V z u := fun i hi => (a i hi).symm
  have e : q*q*(p+1)≤3*p*q+q*((q-2)*p) := by
    have d := Nat.sub_add_cancel h.left.le
    have w : q*q*(p+1)=q*q+2*p*q+q*((q-2)*p) := by
      symm
      linear_combination q*p*d
    rw [w]
    nlinarith
  have bud := b.budget h.swap
  have ll := Nat.mul_le_mul_right (sparse q f V).card (show q ≤ p-1 by omega)
  rw [mul_comm q,mul_comm (p-1)] at ll
  have lm := Nat.mul_le_mul_left q big
  have sub : (sparse q f V).card*q ≤ 3*p*q := by omega
  have cnt := Nat.le_of_mul_le_mul_right sub (Tree.prime q).pos
  have hi := b.sparse_image h.swap
  have sz := holes_card p f V
  omega

#print axioms Family.few_holes
end Torus.Strips
