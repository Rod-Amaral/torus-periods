import TorusFiveEightBudget

namespace Torus.Eight
open Finset
variable (B : Board)

theorem origin : (0 : V) ∈ colors := low_mem 0

theorem Board.large : ∃ i, 3 ≤ (B.row i 0).card := by
  by_contra! h
  have two (t : V) : (B.row 0 t).card ≤ 2 := by
    by_cases sm : (B.row 0 t).Nonempty
    · obtain ⟨j,hj⟩ := sm
      have e : B.row 0 t=B.row j 0 := by
        have u := (B.mem _ _ _).mp hj
        rw [Board.d,low_sub] at u
        ext k
        simp only [Board.mem,Board.d,low_sub,← u,sub_left_inj,sub_eq_zero]
      rw [e];exact Nat.le_of_lt_succ (h j)
    simp [Finset.not_nonempty_iff_eq_empty.mp sm]
  have z := sum_le_sum (s:=colors) (fun t _ => two t)
  rw [B.total,sum_const,card_colors] at z
  exact (by decide : ¬ (10:ℕ) ≤ 4 • (2:ℕ)) z

theorem Board.distinct {i j : I} (large : 3 ≤ (B.row i 0).card)
    (ne : i ≠ j) : mid (B.d i j) ≠ 0 := by
  intro e
  have a : 0 < ((univ.erase i).filter (fun j => mid (B.d i j)=0)).card :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,mem_univ _⟩,e⟩⟩
  have l := B.size i
  omega

theorem three : ∀ a b t : V, a ∈ colors → b ∈ colors → t ∈ colors → a ≠ 0 → b ≠ 0 →
    b-a ≠ 0 → t ≠ 0 → t=a ∨ t=b ∨ t=b-a := by
  have z : colors = {(0,0),(0,4),(4,0),(4,4)} := by decide +kernel
  intro a b t ha hb ht
  rw [z] at ha hb ht
  simp only [mem_insert,mem_singleton] at ha hb ht
  rcases ha with rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl <;>
    rcases ht with rfl|rfl|rfl|rfl <;> decide

theorem mid_mem : ∀ x : V, low x=0 → mid x ∈ colors := by decide +kernel

theorem Board.pair {i j : I} (ij : i ≠ j) (same : low (B.d i j)=0)
    (d : mid (B.d i j) ≠ 0) : (B.row i (mid (B.d i j))).card ≤ 2 := by
  have h := B.loss i j ij same _ d
  have k := double _ same d
  omega

theorem Board.shape (i : I) (h : 3 ≤ (B.row i 0).card) (t : V) (ht : t ∈ colors)
    (nz : t ≠ 0) : (B.row i t).card ≤ 2 := by
  have hi : i ∈ B.row i 0 := (B.mem _ _ _).mpr (by rw [Board.d,sub_self];rfl)
  obtain ⟨j,hj,k,hk,jk⟩ := one_lt_card.mp
    (show 1 < ((B.row i 0).erase i).card by rw [card_erase_of_mem hi];omega)
  have ij := (mem_erase.mp hj).1.symm
  have ik := (mem_erase.mp hk).1.symm
  have a := (B.mem _ _ _).mp (mem_erase.mp hj).2
  have b := (B.mem _ _ _).mp (mem_erase.mp hk).2
  have c : low (B.d j k)=0 := by
    rw [Board.d,low_sub,sub_eq_zero] at a b ⊢
    exact b.trans a.symm
  have x := B.distinct h ij
  have y := B.distinct h ik
  have z := B.distinct (i:=j) (by rwa [← B.same i j a]) jk
  have e : mid (B.d i k)-mid (B.d i j) = mid (B.d j k) := by
    rw [← mid_sub,Board.d,Board.d,Board.d,sub_sub_sub_cancel_right]
  rcases three _ _ _ (mid_mem _ a) (mid_mem _ b) ht x y (e.trans_ne z) nz with f|f|f
  · rw [f];exact B.pair ij a x
  · rw [f];exact B.pair ik b y
  rw [f,e,B.same i j a]
  exact B.pair jk c z

theorem Board.distribution (i : I) (h : 3 ≤ (B.row i 0).card) (t : V) (ht : t ∈ colors) :
    (B.row i t).card = 2 + (if t=0 then 2 else 0) := by
  have le (u : V) (hu : u ∈ colors) : (B.row i u).card ≤ 2+(if u=0 then 2 else 0) := by
    split
    · subst u; have := B.size i; omega
    · exact B.shape i h u hu ‹_›
  have tot : ∑ u ∈ colors, (B.row i u).card = ∑ u ∈ colors, (2 + if u=0 then 2 else 0) := by
    rw [B.total,sum_add_distrib,sum_const,card_colors,sum_ite_eq']
    simp [origin]
  exact (sum_eq_sum_iff_of_le le).mp tot t ht

#print axioms Board.distribution
end Torus.Eight
