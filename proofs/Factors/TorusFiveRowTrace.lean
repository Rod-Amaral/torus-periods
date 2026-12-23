import TorusFiveRowWeight
namespace Torus.RowGraph
open Finset Torus.Tree
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}

structure Trace (f : F → F) (x : F) (L : Finset F) : Prop where
  sub : L ⊆ univ.erase x
  inj : Set.InjOn (slope f x) ↑L
  cover : L.image (slope f x) = (univ.erase x).image (slope f x)
  allzero : ∀ i∈univ.erase x, i∉L → slope f x i=0
  count : L.card+defects f x+1=p

theorem Oblique.trace (h : Oblique f) (x : F) : ∃ L, Trace f x L := by
  let V := univ.erase x
  let S := outside f x
  have sub : S ⊆ V := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => (mem_filter.mp hi).2 (by rw [e]),mem_univ _⟩
  have v : V.card + 1=p := (card_erase_add_one (mem_univ x)).trans (by rw [card_univ,ZMod.card])
  have size : rowSize f x+S.card=p := sizes f x
  have zero {i} (hi : i∉S) : slope f x i=0 := by
    have e : f i=f x := by_contra fun ne => hi (mem_filter.mpr ⟨mem_univ _,ne⟩)
    simp [slope,e]
  by_cases no : V⊆S
  · have eq := Subset.antisymm no sub
    rw [←eq] at size
    refine ⟨V,Subset.rfl,?_,rfl,fun _ a b => (b a).elim,?_⟩
    · rw [eq]
      exact h x
    unfold defects
    omega
  obtain ⟨r,rv,rn⟩ := not_subset.mp no
  let L := insert r S
  have l : L⊆V := insert_subset rv sub
  have j : Set.InjOn (slope f x) ↑L := by
    have ne (i) (hi : i∈S) : slope f x i ≠ slope f x r := by
      rw [zero rn]
      exact div_ne_zero (sub_ne_zero.mpr (mem_filter.mp hi).2)
        (sub_ne_zero.mpr (mem_erase.mp (sub hi)).1)
    intro i hi j hj e
    rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with b|b
    · exact b.symm
    · exact (ne _ b e.symm).elim
    · subst j; exact (ne _ a e).elim
    exact h x a b e
  have count : L.card=S.card+1 := card_insert_of_notMem rn
  have le := card_le_card l
  refine ⟨L,l,j,Subset.antisymm (image_mono _ l) ?_,?_,?_⟩
  · intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    by_cases inS : u∈S
    · exact mem_image_of_mem _ (mem_insert_of_mem inS)
    exact mem_image.mpr ⟨r,mem_insert_self _ _,(zero rn).trans (zero inS).symm⟩
  · intro i _ n
    exact zero fun e => n (mem_insert_of_mem e)
  unfold defects
  omega

theorem Oblique.missing_size (h : Oblique f) (x : F) :
    (absent f x).card=defects f x+1 := by
  obtain ⟨L,l⟩ := h.trace x
  rw [absent,←l.cover,card_sdiff_of_subset (subset_univ _),
    card_image_iff.mpr l.inj,card_univ,ZMod.card]
  have := l.count
  omega

theorem Oblique.zero_absent (_h : Oblique f) (x : F) :
    0∈absent f x ↔ rowSize f x=1 := by
  have ne (i) (hi : i∈outside f x) : slope f x i≠0 := by
    have e := (mem_filter.mp hi).2
    exact div_ne_zero (sub_ne_zero.mpr e) (sub_ne_zero.mpr (fun g => e (by rw [g])))
  have hit : x∈Square.part f x := by simp
  constructor
  · intro e
    have all : Square.part f x = {x} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hit,?_⟩
      intro y hy
      by_contra t
      exact (mem_sdiff.mp e).2 (mem_image.mpr ⟨y,mem_erase.mpr ⟨t,mem_univ _⟩,
        by simp [slope,Square.mem_part.mp hy]⟩)
    rw [rowSize,all,card_singleton]
  intro one
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  rintro hh
  obtain ⟨u,hu,eq⟩ := mem_image.mp hh
  have pos : u∈Square.part f x := Square.mem_part.mpr (by_contra fun n => ne u
    (mem_filter.mpr ⟨mem_univ _,n⟩) eq)
  exact (mem_erase.mp hu).1 (card_le_one.mp one.le _ pos _ hit)

#print axioms Oblique.zero_absent
#print axioms Oblique.missing_size
end Torus.RowGraph
