import TorusFiveBuckets

/-! Any nonconstant partial graph in F5 with no inclined triple uses at
    least its size minus one nonzero slopes. -/
namespace Torus.Five
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {S E : Finset K} {f : K → K}

structure Partial (S E : Finset K) (f : K → K) : Prop where
  nz : 0 ∉ E
  avoid : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t ∈ E, f j-f i ≠ t*(j-i)
  clean : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, f j ≠ f i → f k ≠ f i →
    (f j-f i)*(k-i)=(f k-f i)*(j-i) → j=k

namespace Partial

def group (S : Finset K) (f : K → K) (a : K) := S.filter fun i => f i=a

theorem many (h : Partial S E f) (mass : 6 ≤ S.card+E.card) {x : K} (hx : x ∈ S) :
    2 ≤ (group S f (f x)).card := by
  let A := S.filter fun i => f i ≠ f x
  let u := fun i => (f i-f x)/(i-x)
  have dn {i : K} (hi : i ∈ A) : i-x ≠ 0 :=
    sub_ne_zero.mpr fun e => (mem_filter.mp hi).2 (congrArg f e)
  have inj : Set.InjOn u A := by
    intro i hi j hj eq
    exact h.clean x hx i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      (mem_filter.mp hi).2 (mem_filter.mp hj).2 ((div_eq_div_iff (dn hi) (dn hj)).mp eq)
  have dis : Disjoint (A.image u) (insert 0 E) := by
    apply disjoint_left.mpr
    intro r hr he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    rcases mem_insert.mp he with z|m
    · exact div_ne_zero (sub_ne_zero.mpr (mem_filter.mp hi).2) (dn hi) z
    exact h.avoid x hx i (mem_filter.mp hi).1 (sub_ne_zero.mp (dn hi)).symm (u i) m
      (div_mul_cancel₀ _ (dn hi)).symm
  have bound := card_le_card (subset_univ (A.image u ∪ insert 0 E))
  rw [card_union_of_disjoint dis,card_image_iff.mpr inj,card_insert_of_notMem h.nz,
    card_univ,ZMod.card] at bound
  have total : (group S f (f x)).card + A.card = S.card :=
    card_filter_add_card_filter_not (s:=S) (fun i => f i=f x)
  omega

theorem pair (h : Partial S E f) {a b : K} (ne : a ≠ b)
    (pa : (group S f a).Nonempty) (pb : (group S f b).Nonempty) :
    (group S f a).card + (group S f b).card + E.card ≤ 5 := by
  let u := fun s : K => (b-a)/s
  let D := E.image u
  have nz (s : K) (hs : s ∈ E) : s ≠ 0 := by rintro rfl;exact h.nz hs
  have ba := sub_ne_zero.mpr ne.symm
  have inj : Set.InjOn u E := by
    intro s hs t ht eq
    exact (mul_left_cancel₀ ba ((div_eq_div_iff (nz s hs) (nz t ht)).mp eq)).symm
  have no : 0 ∉ D := by
    intro m
    obtain ⟨s,hs,e⟩ := mem_image.mp m
    exact div_ne_zero ba (nz _ hs) e
  have sep (t : K) (ht : t ∈ insert 0 D) (x : K) (hx : x ∈ group S f a)
      (y : K) (hy : y ∈ group S f b) : x+t ≠ y := by
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    have xy : x ≠ y := by rintro rfl;exact ne (ex.symm.trans ey)
    intro e
    rcases mem_insert.mp ht with z|m
    · exact xy (by simpa [z] using e)
    obtain ⟨s,hs,rfl⟩ := mem_image.mp m
    apply h.avoid x hx y hy xy s hs
    rw [ex,ey,← e,add_sub_cancel_left]
    exact (mul_div_cancel₀ _ (nz _ hs)).symm
  have q := translate _ _ _ pa pb (insert_nonempty 0 D) sep
  rw [card_insert_of_notMem no,show D.card = E.card from card_image_iff.mpr inj] at q
  omega

theorem fixed (h : Partial S E f) (mass : 6 ≤ S.card+E.card) :
    ∀ x ∈ S, ∀ y ∈ S, f x=f y := by
  intro x hx y hy
  by_contra ne
  let D := S.image f
  have maps : Set.MapsTo f S D := fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  have total : S.card = ∑ a ∈ D, (group S f a).card := card_eq_sum_card_fiberwise maps
  have lo : ∑ _ ∈ D, 2 ≤ S.card := by
    apply le_trans _ total.symm.le
    apply sum_le_sum
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact h.many mass hi
  rw [sum_const,smul_eq_mul] at lo
  have ub := card_le_card (subset_univ S)
  rw [card_univ,ZMod.card] at ub
  have sub : ({f x,f y} : Finset K) ⊆ D := by
    intro a ha
    rcases mem_insert.mp ha with e|e
    · exact mem_image.mpr ⟨x,hx,e.symm⟩
    exact mem_image.mpr ⟨y,hy,(mem_singleton.mp e).symm⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_pair ne];omega)
  rw [← eq,sum_insert (by simp [ne]),sum_singleton] at total
  have := h.pair ne ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  omega

#print axioms fixed
end Partial
end Torus.Five
