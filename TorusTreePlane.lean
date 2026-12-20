import TorusTreeField

/-! A planar obstruction at the parent of the last varying digit. -/
namespace Torus.Tree
open Finset Square
variable {p : ℕ} [Fact p.Prime]

def repeated {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) :=
  univ.filter fun i => (part f i).card = 2

def shear (f : ZMod p → ZMod p) (t x : ZMod p) := f x - t*x

theorem shear_iff (f : ZMod p → ZMod p) (t x y : ZMod p) :
    shear f t y = shear f t x ↔ f y - f x = t * (y-x) := by
  unfold shear
  rw [mul_sub]
  constructor <;> intro e <;> linear_combination e

theorem shear_slope {f : ZMod p → ZMod p} {t x y : ZMod p} (hne : y ≠ x) :
    shear f t y = shear f t x ↔ slope f x y = t := by
  rw [shear_iff,slope,div_eq_iff (sub_ne_zero.mpr hne)]

theorem repeat_bound (ho : 2 < p) (g : ZMod p → ZMod p) :
    (repeated g).card ≤ p-1 := by
  have hp : Nat.Prime p := Fact.out
  have sub : ∀ i ∈ repeated g, part g i ⊆ repeated g := by
    intro i hi j hj
    exact mem_filter.mpr ⟨mem_univ _,by rw [same (mem_part.mp hj)]; exact (mem_filter.mp hi).2⟩
  have even : 2 ∣ (repeated g).card := partition_dvd g sub
    (fun i hi => dvd_of_eq (mem_filter.mp hi).2.symm)
  have ub := card_le_univ (repeated g)
  rw [ZMod.card] at ub
  have ne : (repeated g).card ≠ p := by
    intro e
    rw [e] at even
    exact Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two ho.ne') (even_iff_two_dvd.mpr even)
  omega

theorem arc_repeats (ho : 2 < p) (f : ZMod p → ZMod p)
    (cap : ∀ t i, (part (shear f t) i).card ≤ 2) :
    (repeated f).card = p-1 := by
  have hit (x y : ZMod p) (ne : y ≠ x) :
      (univ.filter fun t => shear f t y = shear f t x).card = 1 := by
    have e : (univ.filter fun t => shear f t y = shear f t x) = {slope f x y} := by
      ext t; simp [shear_slope ne,eq_comm]
    rw [e,card_singleton]
  have count (x : ZMod p) :
      (∑ t, (part (shear f t) x).card) = p+(p-1) := by
    simp only [part,card_filter]
    rw [sum_comm]
    have eq (y : ZMod p) : (∑ t, if shear f t y = shear f t x then 1 else 0 : ℕ) =
        if y = x then p else 1 := by
      by_cases h : y = x
      · simp [h,ZMod.card]
      rw [← card_filter, hit _ _ h,ite_eq_right h]
    simp_rw [eq]
    rw [← add_sum_erase _ _ (mem_univ x)]
    have e : (∑ y ∈ univ.erase x, if y = x then p else 1) = p-1 := by
      rw [sum_congr rfl (g:=fun _ => 1) (fun y hy => ite_eq_right (mem_erase.mp hy).1)]
      simp [ZMod.card]
    simp [e]
  have eq (t : ZMod p) :
      (∑ x, (part (shear f t) x).card) = p + (repeated (shear f t)).card := by
    have e (x : ZMod p) : (part (shear f t) x).card =
        1 + (if (part (shear f t) x).card = 2 then 1 else 0) := by
      have := cap t x
      have pos : 0 < (part (shear f t) x).card := card_pos.mpr ⟨x,mem_part.mpr rfl⟩
      split <;> omega
    unfold repeated
    rw [card_filter]
    have one : ∑ _ : ZMod p, (1:ℕ) = p := by simp [ZMod.card]
    conv => rhs; lhs; rw [← one]
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => e x)
  have total : (∑ t, (repeated (shear f t)).card) = ∑ _ : ZMod p, (p-1) := by
    have h := sum_congr (rfl : (univ : Finset (ZMod p)) = univ) (fun t _ => eq t)
    rw [sum_comm] at h
    simp_rw [count] at h
    rw [sum_add_distrib,sum_add_distrib] at h
    exact (Nat.add_left_cancel h).symm
  have e := (sum_eq_sum_iff_of_le (fun t _ => repeat_bound ho (shear f t))).mp total
    0 (mem_univ _)
  simpa [show shear f 0 = f by ext x; simp [shear]] using e

/-- A projected family of p² points. Within every column the groups of
size two account for p−1 points. No possible external contribution e
lets the projected lines respect all the capacity and parity constraints. -/
theorem crowded {α β : Type} [Fintype α] [DecidableEq β] (ho : 2 < p)
    (L : α → ZMod p) (K : α → β) (e : ℕ)
    (refineL : ∀ i j, K i = K j → L i = L j)
    (size : Fintype.card α = p*p) (rep : (repeated K).card = p*(p-1))
    (small : ∀ i, (part K i).card ≤ 2)
    (bound : ∀ i, (part L i).card + e ≤ p + (part K i).card)
    (tight : ∀ i ∈ repeated K, (part L i).card + e = p+2 ∨ (part L i).card + e = 2) :
    False := by
  have hp : Nat.Prime p := Fact.out
  have eq : p*(p-1) = p*p-p := by rw [Nat.mul_sub,mul_one]
  have lt := Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) hp.pos
  rw [mul_one] at lt
  have sing : ∃ a : α, a ∉ repeated K := by
    by_contra! h
    have hu : repeated K = univ := eq_univ_of_forall h
    rw [hu,card_univ,size] at rep
    omega
  obtain ⟨a,ha⟩ := sing
  have a1 : (part K a).card < 2 := lt_of_le_of_ne (small a)
    (fun h => ha (mem_filter.mpr ⟨mem_univ _,h⟩))
  have lines (s : Finset α) :
      s.card = ∑ t : ZMod p, (s.filter fun x => L x = t).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have byone : e ≤ 1 := by
    by_contra! h
    have le (t : ZMod p) (_ : t ∈ univ) :
        (univ.filter fun x => L x = t).card ≤ p := by
      by_cases he : ∃ i, L i = t
      · obtain ⟨i,rfl⟩ := he
        change (part L i).card ≤ p
        have := bound i
        have := small i
        omega
      · have hz : (univ.filter fun x => L x = t) = ∅ :=
          filter_eq_empty_iff.mpr fun i _ q => he ⟨i,q⟩
        simp [hz]
    have sum : (∑ t, (univ.filter fun x => L x = t).card) = ∑ _ : ZMod p, p := by
      rw [← lines,card_univ,size,sum_const,card_univ,ZMod.card,smul_eq_mul]
    have h' : (part L a).card = p :=
      (sum_eq_sum_iff_of_le le).mp sum (L a) (mem_univ _)
    have := bound a
    omega
  have big (i : α) (hi : (part L i).card + e = p+2) :
      part L i ⊆ repeated K := by
    intro j hj
    have le := bound j
    rw [same (mem_part.mp hj)] at le
    exact mem_filter.mpr ⟨mem_univ _, by have := small j; omega⟩
  have twin (i : α) (hi : i ∈ repeated K) (h0 : e = 0) : part L i = part K i := by
    symm
    apply eq_of_subset_of_card_le
    · exact fun j hj => mem_part.mpr (refineL j i (mem_part.mp hj))
    rw [(mem_filter.mp hi).2]
    rcases tight i hi with h|h
    · have even : 2 ∣ (part L i).card := by
        apply partition_dvd K
        · intro j hj k hk
          exact mem_part.mpr ((refineL k j (mem_part.mp hk)).trans (mem_part.mp hj))
        · intro j hj
          rw [(mem_filter.mp (big i h hj)).2]
      have odd := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two ho.ne')
      rw [even_iff_two_dvd] at odd
      omega
    · omega
  rcases Nat.eq_zero_or_pos e with h0|he
  · have le (t : ZMod p) (_ : t ∈ univ) :
        ((repeated K).filter fun x => L x = t).card ≤ 2 := by
      by_cases h : ∃ i ∈ repeated K, L i = t
      · obtain ⟨i,hi,rfl⟩ := h
        have sub : ((repeated K).filter fun x => L x = L i) ⊆ part L i :=
          fun _ hj => mem_part.mpr (mem_filter.mp hj).2
        exact (card_le_card sub).trans (by rw [twin i hi h0]; exact small i)
      · rw [filter_eq_empty_iff.mpr (fun x hx he => h ⟨x,hx,he⟩)]
        simp
    have zero : ((repeated K).filter fun x => L x = L a) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro i hi h
      have ha' : a ∈ part L i := mem_part.mpr h.symm
      rw [twin i hi h0,mem_part] at ha'
      exact ha (mem_filter.mpr ⟨mem_univ _,by rw [same ha']; exact (mem_filter.mp hi).2⟩)
    have sl := sum_lt_sum le ⟨L a,mem_univ _,by rw [zero,card_empty]; decide⟩
    rw [← lines,rep,sum_const,card_univ,ZMod.card,smul_eq_mul] at sl
    exact (Nat.not_lt.mpr (show 2 ≤ p-1 by omega)) (Nat.lt_of_mul_lt_mul_left sl)
  · have huge (i) (hi : i ∈ repeated K) : (part L i).card = p+1 := by
      have sub : part K i ⊆ part L i := fun j hj => mem_part.mpr (refineL j i (mem_part.mp hj))
      have le := card_le_card sub
      rw [(mem_filter.mp hi).2] at le
      have := tight i hi
      omega
    have hdiv : p+1 ∣ (repeated K).card := by
      apply partition_dvd L
      · exact fun i hi => big i (by have := huge i hi; omega)
      · exact fun i hi => dvd_of_eq (huge i hi).symm
    rw [rep] at hdiv
    have co : (p+1).Coprime p := by simp
    have := Nat.le_of_dvd (show 0 < p-1 by omega) (co.dvd_of_dvd_mul_left hdiv)
    omega

#print axioms crowded

end Torus.Tree
