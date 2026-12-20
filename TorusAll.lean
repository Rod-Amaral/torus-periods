import TorusExact
import TorusClosed

/-!
# Least positive periods for all widths

For each width greater than one the explicit integer expression is the
least period of the maximum cardinality of a set of distinct points.
At width one the first height is exceptional and no positive shift works.
-/
namespace Torus

theorem all_widths (m : ℕ) (hm : 1 < m) :
    IsLeast {M | SetPeriod m M} (exactFormula m) ∧
    ∀ M, SetPeriod m M → exactFormula m ∣ M := by
  simp only [setPeriod_iff hm]
  exact formula_period m hm

/-- The nonrecursive version with gcds of maximal minors. -/
theorem closed_all_widths (m : ℕ) (hm : 1 < m) :
    IsLeast {M | SetPeriod m M} (detFormula m) ∧
    ∀ M, SetPeriod m M → detFormula m ∣ M := by
  rw [detFormula_eq]
  exact all_widths m hm

/-- All positive shifts are decided by one divisibility test. -/
theorem period_iff_formula_dvd {m M : ℕ} (hm : 1 < m) :
    SetPeriod m M ↔ 0 < M ∧ exactFormula m ∣ M := by
  refine ⟨fun h => ⟨h.1,(all_widths m hm).2 M h⟩,?_⟩
  rintro ⟨pos,k,rfl⟩
  exact (setPeriod_iff hm).mpr
    ⟨pos,fun _ hn => (formula_period m hm).1.1.multiple hn k⟩

theorem one_no_period (M : ℕ) : ¬ SetPeriod 1 M := by
  rintro ⟨hp,h⟩
  obtain ⟨t,⟨⟨S,hs,_⟩,_⟩,_,big⟩ := h 1 Nat.one_pos
  have sm : t ≤ 1 := by simpa [hs] using S.card_le_univ
  let A : Fin 1 × Fin (1+M) := (0,⟨0,by omega⟩)
  let B : Fin 1 × Fin (1+M) := (0,⟨1,by omega⟩)
  have he : A ≠ B := fun h => by
    have e : (0:ℕ) = 1 := congrArg (fun z => z.2.val) h
    omega
  have two : HasSet 1 (1+M) 2 := by
    refine ⟨{A,B},Finset.card_pair he,?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl|rfl) b (rfl|rfl) c (rfl|rfl) <;> simp
  exact (by omega : ¬ 2 ≤ t) (big two)

/-- The formula specializes to the geometric theorem on separated primes. -/
theorem formula_two_primes (q p : ℕ) (hq : q.Prime) (hp : p.Prime)
    (range : (q = 2 ∧ 29 ≤ p) ∨ (2 < q ∧ 8*q^3 < p)) :
    exactFormula (q*p) =
      q^(Nat.clog q (p+1) + (if q = 2 then 0 else 1)) * p^2 :=
  (all_widths (q*p) (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos))).1.unique
    (exact_set_period q p hq hp range)

theorem formula58 : exactFormula 58 = 26912 :=
  (all_widths 58 (by decide)).1.unique width58

theorem formula669 : exactFormula 669 = 36252441 :=
  (all_widths 669 (by decide)).1.unique width669

/-- Quadratic divisibility restriction on *every* torus period. -/
theorem period_square {m M : ℕ} (hm : 1 < m) (h : SetPeriod m M) : m^2 ∣ 2*M :=
  square_dvd_twice hm ((setPeriod_iff hm).mp h)

theorem no_correction {m p : ℕ} (h : threshold m p ≤ floorExp p (m.factorization p)) :
    exponent m p = floorExp p (m.factorization p) := by
  simp [exponent,Nat.sub_eq_zero_of_le h]

theorem formula_binary (a : ℕ) (ha : 0 < a) : exactFormula (2^a) = 2^(2*a-1) := by
  have eq : threshold (2^a) 2 ≤ floorExp 2 ((2^a).factorization 2) := by
    rw [threshold,Nat.ordCompl_self_pow Nat.prime_two,mul_one,Nat.clog_eq_one le_rfl le_rfl,
      Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
    simp only [floorExp,cost,↓reduceIte]
    omega
  rw [exactFormula,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,Finset.prod_singleton,
    no_correction eq,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  rfl

theorem binary_least (a : ℕ) (ha : 0 < a) :
    IsLeast {M | SetPeriod (2^a) M} (2^(2*a-1)) := by
  rw [← formula_binary a ha]
  exact (all_widths _ (Nat.one_lt_pow ha.ne' (by decide : 1 < 2))).1

theorem prime_exponent {m p : ℕ} (ho : 2 < p)
    (ha : m.factorization p = 1) (big : 2 * ordCompl[p] m ≤ p) (hr : 0 < m) :
    exponent m p = 2 := by
  have hc := Nat.clog_eq_one (Nat.le_mul_of_pos_right _ (Nat.ordCompl_pos p hr.ne')) big
  have ne := ho.ne'
  have eq : threshold m p ≤ floorExp p (m.factorization p) := by
    rw [threshold,hc,ha]
    simp [cost,ne,floorExp]
  rw [no_correction eq,ha]
  simp [floorExp,ne]

theorem formula_odd_prime (p : ℕ) (hp : p.Prime) (ho : 2 < p) :
    exactFormula p = p^2 := by
  have h : ordCompl[p] p = 1 := by rw [hp.factorization_self,pow_one,Nat.div_self hp.pos]
  rw [exactFormula,hp.primeFactors,Finset.prod_singleton,
    prime_exponent ho hp.factorization_self (by rw [h,mul_one]; exact ho.le) hp.pos]

theorem odd_prime_least (p : ℕ) (hp : p.Prime) (ho : 2 < p) :
    IsLeast {M | SetPeriod p M} (p^2) := by
  rw [← formula_odd_prime p hp ho]
  exact (all_widths _ hp.one_lt).1

#print axioms period_square
#print axioms binary_least
#print axioms odd_prime_least
#print axioms all_widths
#print axioms closed_all_widths
#print axioms period_iff_formula_dvd
#print axioms one_no_period
#print axioms formula_two_primes
#print axioms formula58
#print axioms formula669
end Torus
