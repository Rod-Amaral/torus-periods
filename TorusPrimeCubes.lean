import TorusCubeGraph

/-!
For every prime p ≥ 7 the least period at width p³ is p⁷.
The same construction works for all higher powers with cost floor(5a/2).
-/
namespace Torus
variable {p m M : ℕ}
theorem block_amplifies (hp : p.Prime) (ho : 7 ≤ p) {r a : ℕ} (hr : 0 < r) (ha : 0 < a) (co : r.Coprime p) :
    Amplifies r p a (Nat.clog p (2*r) + Cube.need a) := by
  intro s hd
  let _ : Fact p.Prime := ⟨hp⟩
  exact Cube.product ho r s a _ (Nat.clog p (2*r)) ha hr
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos r))
    (divisor_coprime hp co hd)
    ((tau_bound r s).trans (Nat.le_pow_clog hp.one_lt _)) le_rfl

theorem block_clip (hp : p.Prime) (ho : 7 ≤ p) {r a L : ℕ} (hr : 0 < r) (ha : 0 < a) (co : r.Coprime p)
    (hL : SetPeriod (r*p^a) L) :
    SetPeriod (r*p^a) (ordCompl[p] L * p^(Nat.clog p (2*r)+Cube.need a)) := by
  have hm := (Nat.one_lt_pow ha.ne' hp.one_lt).trans_le
    (Nat.le_mul_of_pos_left _ hr)
  exact (setPeriod_iff hm).mpr
    ((block_amplifies hp ho hr ha co).clip hp hr co hm ((setPeriod_iff hm).mp hL))

theorem block_period (hp : p.Prime) (ho : 7 ≤ p) (a : ℕ) (ha : 0 < a) : SetPeriod (p^a) (p^(5*a/2)) := by
  have hm := Nat.one_lt_pow ha.ne' hp.one_lt
  have ht : SetPeriod (1*p^a) (period (p^a)) := by
    rw [one_mul,setPeriod_iff hm]
    exact ⟨period_pos _,fun n hn => periodic _ n hm hn⟩
  have h := block_clip hp ho Nat.one_pos ha (Nat.coprime_one_left p) ht
  rw [one_mul,period,Nat.primeFactors_prime_pow ha.ne' hp,Finset.prod_singleton,
    Nat.ordCompl_self_pow hp, one_mul,mul_one,Nat.clog_eq_one le_rfl hp.two_le,
    show 1+Cube.need a = 5*a/2 by unfold Cube.need; omega] at h
  exact h

theorem block_shorter (hp : p.Prime) (ho : 7 ≤ p) (a : ℕ) (ha : 3 ≤ a) : p^(5*a/2) < period (p^a) := by
  rw [period,Nat.primeFactors_prime_pow (by omega : a ≠ 0) hp, Finset.prod_singleton,
    threshold,Nat.ordCompl_self_pow hp,mul_one,Nat.clog_eq_one le_rfl hp.two_le,
    cost,Nat.factorization_pow_self hp,ite_eq_right (by omega : p ≠ 2)]
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)

theorem prime_cube_exponent (hm : 1 < m) (hp : p.Prime) (ho : 7 ≤ p)
    (he : m.factorization p = 3) (big : 2 * ordCompl[p] m ≤ p) :
    (exactFormula m).factorization p = 7 := by
  obtain ⟨h,least⟩ := formula_period _ hm
  have hn : m ≠ 0 := by omega
  have hr := Nat.ordCompl_pos p hn
  have ha : 0 < m.factorization p := by omega
  have co := (Nat.coprime_ordCompl hp hn).symm
  have de : ordCompl[p] m * ordProj[p] m = m := Nat.div_mul_cancel (Nat.ordProj_dvd m p)
  apply le_antisymm
  · have hi := (amplification_iff hp hr ha co (by rwa [de])
      (show IsPeriod _ (exactFormula m) by rw [de]; exact h.1)
      (by rw [de]; exact least)).mp (block_amplifies hp ho hr ha co)
    rw [Nat.clog_eq_one (Nat.le_mul_of_pos_right _ hr) big,he] at hi
    exact hi
  · have lo := odd_power_dvd hm hp (by omega) (by omega) ((setPeriod_iff hm).mpr h.1)
    rw [he] at lo
    exact (hp.pow_dvd_iff_le_factorization h.1.1.ne').mp lo

theorem formula_prime_cube (hp : p.Prime) (ho : 7 ≤ p) :
    exactFormula (p^3) = p^7 := by
  have hm := Nat.one_lt_pow (by decide : 3 ≠ 0) hp.one_lt
  obtain ⟨h,least⟩ := all_widths _ hm
  have he := Nat.factorization_pow_self (n:=3) hp
  have lo := odd_power_dvd hm hp (by omega) (by rw [he]; decide) h.1
  rw [he] at lo
  exact Nat.dvd_antisymm (least _ (block_period hp ho 3 (by decide))) lo

theorem prime_cube_least (hp : p.Prime) (ho : 7 ≤ p) :
    IsLeast {M | SetPeriod (p^3) M} (p^7) := by
  rw [← formula_prime_cube hp ho]
  exact (all_widths _ (Nat.one_lt_pow (by decide : 3 ≠ 0) hp.one_lt)).1

theorem prime_cube_iff (hp : p.Prime) (ho : 7 ≤ p) :
    SetPeriod (p^3) M ↔ 0 < M ∧ p^7 ∣ M := by
  rw [period_iff_formula_dvd (Nat.one_lt_pow (by decide : 3 ≠ 0) hp.one_lt),formula_prime_cube hp ho]

theorem width1331 : IsLeast {M | SetPeriod 1331 M} 19487171 :=
  prime_cube_least (p:=11) (by decide) (by decide)

#print axioms block_amplifies
#print axioms block_clip
#print axioms block_period
#print axioms block_shorter
#print axioms prime_cube_exponent
#print axioms formula_prime_cube
#print axioms prime_cube_least
#print axioms prime_cube_iff
#print axioms width1331

end Torus
