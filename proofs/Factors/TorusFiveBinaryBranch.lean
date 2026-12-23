import TorusFiveBinaryAdvance

namespace Torus.BinaryBudget
open Finset
variable {k a j h : ℕ} {S R : Finset (Fin k)} {f : Fin k → Point}

theorem branch (c : Cap (2^a) (2^(a+h)) f) (ha : 0<a)
    (rp : 0<R.card) (n : ℕ) (depth : j+n=a) (sp : 0<S.card) (op : opposite f S R)
    (big : 2*2^a < 2*R.card + 2^j*S.card)
    (x : share (fun i => (f i).1) j S) (y : share (fun i => (f i).2) j S) :
    ∃ u∈S, 2^j*price n S.card ≤ ∑ i ∈ S.erase u, costAt a h (f u) (f i) := by
  induction n generalizing S j with
  | zero =>
    rw [add_zero] at depth
    subst j
    have ub := terminal c ha rp op x y
    obtain ⟨u,hu⟩ := card_pos.mp sp
    exact ⟨u,hu,by rw [price,show S.card-1=0 by omega,mul_zero];exact Nat.zero_le _⟩
  | succ n ih =>
    have next := advance c (by omega) sp op big x y
    obtain ⟨T,ts,more,tight,apart⟩ := half sp x
    have large : 2*2^a < 2*R.card + 2^(j+1)*T.card := by
      rw [pow_succ,mul_assoc]
      exact lt_of_lt_of_le big (Nat.add_le_add_left (Nat.mul_le_mul_left _ more) _)
    obtain ⟨u,hu,ub⟩ := ih (S:=T) (j:=j+1) (by omega) (by omega)
      (fun i hi => op i (ts hi)) large tight
      (fun i hi v hv => next i (ts hi) v (ts hv))
    refine ⟨u,ts hu,?_⟩
    have sub := erase_subset_erase u ts
    have eq : S.erase u \ T.erase u = S \ T := by
      ext i
      by_cases e : i=u
      · subst i;simp [hu]
      simp [e]
    have low : (S.card-T.card)*2^j ≤ ∑ i ∈ S \ T, costAt a h (f u) (f i) := by
      rw [←card_sdiff_of_subset ts,←smul_eq_mul,←sum_const]
      apply sum_le_sum
      intro v hv
      obtain ⟨vs,vt⟩ := mem_sdiff.mp hv
      exact charge (by omega) ⟨x u (ts hu) v vs,apart u hu v vs vt,next u (ts hu) v vs⟩
    rw [←sum_sdiff sub,eq]
    apply le_trans (Nat.mul_le_mul_left (2^j) (step n sp more (card_le_card ts)))
    rw [mul_add,mul_comm (2^j) (S.card-T.card),←mul_assoc,←pow_succ]
    exact Nat.add_le_add low ub

theorem estimate (c : Cap (2^a) (2^(a+h)) f) (ha : 0<a)
    (rp : 0<R.card) (sp : 0<S.card) (op : opposite f S R)
    (big : 2*2^a < 2*R.card + S.card) :
    price a S.card ≤ h*(2^a-2^(a-1))+2^(a-1) := by
  obtain ⟨u,hu,cost⟩ := branch c ha rp a (j:=0) (zero_add a) sp op
    (by simpa using big) (by intro i _ j _;simp) (by intro i _ j _;simp)
  simpa using cost.trans (limit ha c (S.erase u) (notMem_erase u S))

#print axioms estimate
end Torus.BinaryBudget
