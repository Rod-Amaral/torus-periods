import TorusSquares

/-!
A finite-field restriction on the last digit at which the output
can vary at the same order as the input.
-/
namespace Torus.Tree
open Finset Polynomial
variable {p : ℕ} [Fact p.Prime]

def outside (f : ZMod p → ZMod p) (x : ZMod p) :=
  univ.filter fun y => f y ≠ f x

def slope (f : ZMod p → ZMod p) (x y : ZMod p) := (f y - f x) / (y - x)

theorem sizes (f : ZMod p → ZMod p) (x : ZMod p) :
    (Square.part f x).card + (outside f x).card = p := by
  simpa only [Square.part,outside,card_univ,ZMod.card] using
    (card_filter_add_card_filter_not (s:=univ) (fun y => f y = f x))

theorem poly_sum (s : Finset (ZMod p)) (hs : s.card < p-1) :
    (∑ x : ZMod p, ∏ y ∈ s, (x-y)) = 0 := by
  let P : Polynomial (ZMod p) := ∏ y ∈ s, (X-C y)
  have deg : P.natDegree < p-1 := by
    apply lt_of_le_of_lt (natDegree_prod_le s (fun y => X-C y))
    simpa using hs
  have eq (x : ZMod p) : ∏ y ∈ s, (x-y) = eval x P := by simp [P,eval_prod]
  simp_rw [eq,eval_eq_sum_range]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← mul_sum,FiniteField.sum_pow_lt_card_sub_one _ i
    (by rw [ZMod.card]; have := mem_range.mp hi; omega),mul_zero]

theorem outside_const {f : ZMod p → ZMod p} {s : Finset (ZMod p)}
    (maps : ∀ i, Set.MapsTo (slope f i) ↑(outside f i) ↑s)
    (inj : ∀ i, Set.InjOn (slope f i) ↑(outside f i))
    {i : ZMod p} (hi : (outside f i).card = s.card) (x : ZMod p) (h : f x = f i) :
    (∏ y ∈ outside f i, (x-y)) * (∏ u ∈ s, u) = ∏ y ∈ outside f i, (f i-f y) := by
  have eq : outside f x = outside f i := by unfold outside; rw [h]
  have sur := surjOn_of_injOn_of_card_le _ (maps x) (inj x)
    (by rw [eq,hi])
  have prod : ∏ y ∈ outside f x, slope f x y = ∏ u ∈ s, u := by
    apply prod_bij (fun y _ => slope f x y) (fun _ hy => maps x hy)
      (fun _ ha _ hb e => inj x ha hb e)
    · intro u hu
      obtain ⟨y,hy,rfl⟩ := sur hu
      exact ⟨y,hy,rfl⟩
    · intros; rfl
  rw [eq] at prod
  rw [← prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro y hy
  have ne : y ≠ x := by
    intro e
    exact (mem_filter.mp hy).2 (e ▸ h)
  rw [slope,h,show x-y = -(y-x) by ring,neg_mul,
    mul_div_cancel₀ _ (sub_ne_zero.mpr ne),neg_sub]

theorem full_single {f : ZMod p → ZMod p} {s : Finset (ZMod p)}
    (maps : ∀ i, Set.MapsTo (slope f i) ↑(outside f i) ↑s)
    (inj : ∀ i, Set.InjOn (slope f i) ↑(outside f i))
    {i : ZMod p} (hi : (outside f i).card = s.card) (non : 0 < s.card) :
    (Square.part f i).card = 1 := by
  have size := sizes f i
  have pos : 0 < (Square.part f i).card := card_pos.mpr ⟨i,Square.mem_part.mpr rfl⟩
  by_contra hn
  let c := ∏ y ∈ outside f i, (f i-f y)
  let d := ∏ u ∈ s, u
  have cn : c ≠ 0 := prod_ne_zero_iff.mpr fun y hy =>
    sub_ne_zero.mpr (Ne.symm (mem_filter.mp hy).2)
  have eq (x : ZMod p) : (∏ y ∈ outside f i, (x-y)) * d =
      if f x = f i then c else 0 := by
    split
    next hx => exact outside_const maps inj hi x hx
    next hx =>
      have hx' : x ∈ outside f i := mem_filter.mpr ⟨mem_univ _,hx⟩
      rw [prod_eq_zero (f:=fun y => x-y) hx' (sub_self x),zero_mul]
  have sum := sum_congr (rfl : (univ : Finset (ZMod p)) = univ) (fun x _ => eq x)
  rw [← sum_mul,poly_sum _ (by omega),zero_mul,← sum_filter,sum_const,nsmul_eq_mul] at sum
  have e : ((Square.part f i).card : ZMod p) * c = 0 := sum.symm
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp e).resolve_right cn)
  have := Nat.le_of_dvd pos hd
  omega

theorem terminal {f : ZMod p → ZMod p} {s : Finset (ZMod p)}
    (maps : ∀ i, Set.MapsTo (slope f i) ↑(outside f i) ↑s)
    (inj : ∀ i, Set.InjOn (slope f i) ↑(outside f i))
    (nz : 0 ∉ s) (non : ∃ a b, f a ≠ f b)
    (tight : ∀ i, s.card ≤ (outside f i).card + 1) :
    s.card = p-1 ∧ ∀ i, (Square.part f i).card ≤ 2 := by
  obtain ⟨a,b,ab⟩ := non
  have pos : 0 < (outside f b).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ab⟩⟩
  have ub (i) := card_le_card_of_injOn _ (maps i) (inj i)
  have ex : ∃ i, (outside f i).card = s.card := by
    by_contra! h
    have same (i) : (Square.part f i).card = (Square.part f b).card := by
      have := sizes f i
      have := sizes f b
      have := h i
      have := h b
      have := ub i
      have := ub b
      have := tight i
      have := tight b
      omega
    have hd : (Square.part f b).card ∣ (univ : Finset (ZMod p)).card :=
      Square.partition_dvd f (fun _ _ => subset_univ _) (fun i _ => dvd_of_eq (same i).symm)
    rw [card_univ,ZMod.card] at hd
    have sz := sizes f b
    have hp : Nat.Prime p := Fact.out
    have he := (Nat.dvd_prime hp).mp hd
    have h1 : (Square.part f b).card = 1 := by omega
    have out : (outside f b).card = p-1 := by omega
    have := h b
    have := ub b
    have hu := card_erase_add_one (mem_univ (0 : ZMod p))
    have l := card_le_card (show s ⊆ univ.erase 0 from fun x hx =>
      mem_erase.mpr ⟨fun e => nz (e ▸ hx),mem_univ _⟩)
    rw [card_univ, ZMod.card] at hu
    omega
  obtain ⟨i,hi⟩ := ex
  have h := full_single maps inj hi (pos.trans_le (ub b))
  have sz := sizes f i
  constructor
  · omega
  · intro j
    have := tight j
    have := sizes f j
    omega

#print axioms terminal

end Torus.Tree
