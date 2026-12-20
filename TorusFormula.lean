import TorusFloor
import TorusCount

/-!
# An arithmetic formula for the least period

Everything on the right is explicit in the width. No table of optima,
search over candidate periods or optimization over point sets is used.
The kernel sums can be very large.
-/

namespace Torus
open Sieve

/-- Count failures at a prime level. Each summand is zero or one.
Only multiples of p^a need to be tested on the full width. -/
def defect (r p a b : ℕ) : ℕ :=
  ∑ s ∈ (period r).divisors, ∑ k ∈ Finset.range (2*r+1),
    if b < Nat.clog p k + cost p a ∧ 0 < count r s k ∧
        ¬ 0 < count (r*p^a) (s*p^b) (p^a*k) then 1 else 0

def exponent (m p : ℕ) : ℕ :=
  let F := floorExp p (m.factorization p)
  F + ∑ i ∈ Finset.range (threshold m p - F),
    if 0 < defect (ordCompl[p] m) p (m.factorization p) (F+i) then 1 else 0

def exactFormula (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p ^ exponent m p

variable {m p r a b L : ℕ}

theorem defect_zero (hp : p.Prime) (hr : 0 < r) (ha : 0 < a) (co : r.Coprime p) :
    defect r p a b = 0 ↔ Amplifies r p a b := by
  unfold defect
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h s hs
    have hs' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs).1 (period_pos r)
    by_cases small : b < Nat.clog p (tau r s) + cost p a
    case neg =>
      exact factor _ _ _ a b _ hp ha hr hs' (divisor_coprime hp co hs)
        (Nat.le_pow_clog hp.one_lt _) (Nat.le_of_not_lt small)
    refine le_antisymm (amplify_bound hp hr hs' (divisor_coprime hp co hs) a b) ?_
    have ht := h s hs (tau r s) (Finset.mem_range.mpr (Nat.lt_succ_of_le (tau_bound r s)))
    split at ht
    · contradiction
    next noGap =>
      apply (count_iff (Nat.mul_pos hr (Nat.pow_pos hp.pos))
        (Nat.mul_pos hs' (Nat.pow_pos hp.pos))).mp
      by_contra hn
      exact noGap ⟨small,(count_iff hr hs').mpr le_rfl, hn⟩
  · intro h s hs k _
    have hs' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs).1 (period_pos r)
    split
    next e =>
      apply (e.2.2 _).elim
      apply (count_iff (Nat.mul_pos hr (Nat.pow_pos hp.pos))
        (Nat.mul_pos hs' (Nat.pow_pos hp.pos))).mpr
      rw [h s hs]
      exact Nat.mul_le_mul_left _ ((count_iff hr hs').mp e.2.1)
    · rfl

theorem exponent_eq (hm : 1 < m) (hL : IsPeriod m L)
    (least : ∀ M, IsPeriod m M → L ∣ M) (hpm : p ∈ m.primeFactors) :
    exponent m p = L.factorization p := by
  obtain ⟨hp,hd,hm0⟩ := Nat.mem_primeFactors.mp hpm
  have hr := Nat.ordCompl_pos p hm0
  have ha := hp.factorization_pos_of_dvd hm0 hd
  have co := (Nat.coprime_ordCompl hp hm0).symm
  have de : ordCompl[p] m * ordProj[p] m = m := Nat.div_mul_cancel (Nat.ordProj_dvd m p)
  have hc : ∀ b, Amplifies (ordCompl[p] m) p (m.factorization p) b ↔
      L.factorization p ≤ b := by
    intro b
    apply amplification_iff hp hr ha co
    · rwa [de]
    · rwa [de]
    · rwa [de]
  have hb : L.factorization p ≤ threshold m p :=
    (hc _).mp (amplifies_ceiling hp hr ha co)
  have step (b : ℕ) : 0 < defect (ordCompl[p] m) p (m.factorization p) b ↔
      b < L.factorization p := by
    rw [Nat.pos_iff_ne_zero,ne_eq,defect_zero hp hr ha co,hc,not_le]
  let F := floorExp p (m.factorization p)
  have low : F ≤ L.factorization p :=
    component_lower hm hL (Nat.mem_primeFactors.mpr ⟨hp,hd,hm0⟩)
  have eq : (Finset.range (threshold m p - F)).filter (fun i => F+i < L.factorization p) =
      Finset.range (L.factorization p - F) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  unfold exponent
  simp only [step]
  rw [← Finset.card_filter, eq, Finset.card_range, Nat.add_sub_of_le low]

theorem formula_eq (hm : 1 < m) (hL : IsPeriod m L) (least : ∀ M, IsPeriod m M → L ∣ M) :
    exactFormula m = L := by
  have hd := least (period m) ⟨period_pos m,fun n hn => periodic m n hm hn⟩
  have sub : L.primeFactors ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨pr,hp',_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,prime_of_period pr (hp'.trans hd),by omega⟩
  calc
    exactFormula m = ∏ p ∈ m.primeFactors, p ^ L.factorization p :=
      Finset.prod_congr rfl fun p hp => by rw [exponent_eq hm hL least hp]
    _ = ∏ p ∈ L.primeFactors, p ^ L.factorization p := by
      symm
      apply Finset.prod_subset sub
      intro p hp hx
      have nd : ¬p ∣ L := fun e => hx (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1,e,hL.1.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd nd,pow_zero]
    _ = L := (Nat.prod_primeFactors_pow_factorization hL.1.ne').symm

theorem formula_period (m : ℕ) (hm : 1 < m) :
    IsLeast {M | IsPeriod m M} (exactFormula m) ∧
    ∀ M, IsPeriod m M → exactFormula m ∣ M := by
  obtain ⟨L,_,hl,dvd⟩ := least_period m hm
  rw [formula_eq hm hl.1 dvd]
  exact ⟨hl,dvd⟩

#print axioms formula_period
end Torus
