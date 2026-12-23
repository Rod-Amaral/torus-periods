import TorusFiveStripHoles
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}

def graphLine (L : P × P) : Finset (XY p) := univ.image (fun i : P => (i,L.1*i+L.2))

theorem graphLine_size (L : P × P) : (graphLine L).card=p := by
  rw [graphLine,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    card_univ,ZMod.card]

theorem graphLine_eq {L : P × P} {x : XY p} :
    x∈graphLine L ↔ x.2-L.1*x.1=L.2 := by
  constructor
  · intro hx
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    simp
  intro e
  exact mem_image.mpr ⟨x.1,mem_univ _,Prod.ext rfl (by dsimp;linear_combination -e)⟩

theorem cross_le {L M : P × P} (d : L≠M) : (graphLine L ∩ graphLine M).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  simp only [mem_inter,graphLine_eq] at hx hy
  have ne : L.1≠M.1 := by
    intro e
    apply d
    exact Prod.ext e (by rw [←hx.1,←hx.2,e])
  have eq : x.1=y.1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination hx.2-hx.1-hy.2+hy.1
  apply Prod.ext eq
  linear_combination hx.1 - hy.1 + L.1*eq

omit [Fintype I] in
theorem missed {L : P × P} (h : L∈sparse p f V) :
    p≤(graphLine L ∩ holes p f V).card+2 := by
  have le : graphLine L \ holes p f V ⊆ (stripe f V L).image (fun i => cell p (f i)) := by
    intro x hx
    obtain ⟨hl,hh⟩ := mem_sdiff.mp hx
    have mem : x∈ V.image (fun i => cell p (f i)) :=
      by_contra fun n => hh (mem_sdiff.mpr ⟨mem_univ _,n⟩)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,graphLine_eq.mp hl⟩,rfl⟩
  have cnt := (card_le_card le).trans (card_image_le.trans (mem_filter.mp h).2)
  have both := card_sdiff_add_card_inter (graphLine L) (holes p f V)
  rw [graphLine_size] at both
  omega

#print axioms cross_le
#print axioms missed
end Torus.Strips
