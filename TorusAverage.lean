import TorusRepeatRows

/-! Average the deficits over tags before choosing the direction. -/
namespace Torus.Average
open Tall
variable {q P L : ℕ} {ι : Type}

def budget (P n : ℕ) := 2*(P-n)+4

theorem total [NeZero q] (V : Finset ι) (w : ι → ZMod q) :
    ∑ d, (part V w d).card = V.card := by
  simpa only [part,Finset.mem_univ,Finset.filter_true] using
    Finset.sum_card_fiberwise_eq_card_filter V Finset.univ w

theorem average [NeZero q] (V : Finset ι) (w : ι → ZMod q) (hl : L ≤ P)
    (many : q*(P-L) ≤ V.card) (small : ∀ t, (part V w t).card ≤ P) :
    ∑ i ∈ V, budget P (part V w (w i)).card ≤ V.card * (2*L+4) := by
  let N := P-L
  let n (t) := (part V w t).card
  have point (t) : n t * budget P (n t) + 2*N*n t ≤ n t * (2*L+4) + 2*N*N := by
    have le : n t ≤ P := small t
    have a : P-n t+n t = P := Nat.sub_add_cancel le
    have b : N+L = P := Nat.sub_add_cancel hl
    unfold budget
    have sq : 2*N*n t ≤ (n t)^2 + N^2 := by
      rcases le_total N (n t) with h|h
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h; rw [hk]; nlinarith
      · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h; rw [hk]; nlinarith
    nlinarith [congrArg (n t * ·) a,congrArg (n t * ·) b]
  have est := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => point t)
  have size : ∑ t, n t = V.card := total V w
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,size,Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul] at est
  have low : q*(2*N*N) ≤ 2*N*V.card := by
    rw [show q*(2*N*N) = 2*N*(q*N) by ring]
    exact Nat.mul_le_mul_left _ many
  have main : ∑ t, n t * budget P (n t) ≤ V.card * (2*L+4) := by omega
  rw [← Finset.sum_fiberwise V w]
  apply le_trans _ main
  apply Finset.sum_le_sum
  intro t _
  apply le_of_eq
  exact Finset.sum_const_nat (fun i hi => by rw [(Finset.mem_filter.mp hi).2])

def slopes (q : ℕ) [NeZero q] : Finset (ZMod q) := Finset.univ.erase 0

theorem chosen [NeZero q] (V : Finset ι) (w : ZMod q → ι → ZMod q) (hl : L ≤ P)
    (ne : V.Nonempty) (many : q*(P-L) ≤ V.card)
    (small : ∀ c t, (part V (w c) t).card ≤ P) :
    ∃ i ∈ V, (∑ c ∈ slopes q, budget P (part V (w c) (w c i)).card) ≤
      (q-1)*(2*L+4) := by
  apply Finset.exists_le_of_sum_le ne
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum (fun c _ => average V (w c) hl many (small c)))
  rw [Finset.sum_const, Finset.sum_const,smul_eq_mul,smul_eq_mul,slopes,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
  exact le_of_eq (by ring)

theorem deficit [NeZero q] (V : Finset ι) (w : ι → ZMod q) (hl : L ≤ P)
    (many : q*(P-L) ≤ V.card) (small : ∀ t, (part V w t).card ≤ P) (t : ZMod q) :
    budget P (part V w t).card ≤ 2*(q*L)+4 := by
  have s := Finset.sum_le_card_nsmul (Finset.univ.erase t)
    (fun r => (part V w r).card) P (fun r _ => small r)
  rw [Finset.card_erase_of_mem (Finset.mem_univ t),Finset.card_univ,ZMod.card,smul_eq_mul] at s
  have delt := Finset.add_sum_erase Finset.univ (fun r => (part V w r).card) (Finset.mem_univ t)
  rw [total] at delt
  have eq : q * P = (q-1) * P + P := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_one_add_one (NeZero.ne q)]
  have sum : q*(P-L)+q*L = q*P := by rw [← Nat.mul_add,Nat.sub_add_cancel hl]
  unfold budget
  omega

end Torus.Average
