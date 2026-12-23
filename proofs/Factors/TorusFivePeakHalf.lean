import TorusFivePeakFour
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p

theorem under_half {I:Type} [Fintype I] [DecidableEq I]
    (H:ℕ) (g:I→ℕ→I)
    (low : ∀ i:I, ∀ x<H,
      2*(∑ l:I, ∑ y∈range H, if l≠i ∧ g l y=g i x then 1 else 0 : ℕ)<H) :
    ∀ i l:I, ∀ x<H, ∀ y<H, g l y=g i x → l=i := by
  let row (v i:I) := ((range H).filter (fun x => g i x=v)).card
  let total (v:I) := ∑ i,row v i
  have large {v i:I} (a : 0<row v i) :
      2*total v < H+2*row v i := by
    obtain ⟨x,hx⟩ := card_pos.mp a
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    have d := low i x (mem_range.mp hx)
    rw [e] at d
    have er : ∑ l:I, ∑ y∈range H, (if l≠i ∧ g l y=v then 1 else 0:ℕ) =
        ∑ l∈univ.erase i,row v l := by
      rw [←add_sum_erase _ _ (mem_univ i)]
      simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero,zero_add]
      apply sum_congr rfl
      intro l hl
      simp [(mem_erase.mp hl).1,row]
    rw [er] at d
    unfold total
    rw [←add_sum_erase _ _ (mem_univ i)]
    omega
  have separate {v:I} (ge:H≤total v) {i l:I} (a:0<row v i) (b:0<row v l) : l=i := by
    by_contra ne
    have le : row v i+row v l≤total v := by
      unfold total
      rw [←add_sum_erase _ _ (mem_univ i)]
      exact Nat.add_le_add_left (single_le_sum (f:=row v)
        (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ _⟩)) _
    have := large a
    have := large b
    omega
  have lim (v:I) (_ : v∈univ) : total v≤H := by
    by_contra! no
    obtain ⟨i,hi,bi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i,row v i≠0 by
      change total v≠0;omega)
    unfold total at no
    rw [sum_eq_single_of_mem i hi (fun l _ ne => Nat.eq_zero_of_not_pos
      fun d => ne (separate no.le (Nat.pos_of_ne_zero bi) d))] at no
    exact no.not_ge (by simpa using card_le_card (filter_subset (fun x => g i x=v) (range H)))
  have eq : ∑ v:I, total v=∑ _v:I, H := by
    unfold total row
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_card_fiberwise_eq_card_filter _ _ (g i)]
    simp
  intro i l x hx y hy d
  apply separate (v:=g i x) ((sum_eq_sum_iff_of_le lim).mp eq _ (mem_univ _)).ge
  · exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,rfl⟩⟩
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr hy,d⟩⟩

#print axioms under_half
end Torus.Pencil
