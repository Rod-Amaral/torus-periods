import TorusSmallGraph

/-! A ternary table gives the least period at width 27. -/
namespace Torus.Short
variable {p M : ℕ}

theorem block_amplifies (C : Table p) (hp : p.Prime) (ho : 3 ≤ p) {r a : ℕ} (hr : 0 < r) (ha : 0 < a) (co : r.Coprime p) :
    Amplifies r p a (Nat.clog p (2*r) + Cube.need a) := by
  intro s hd
  let _ : Fact p.Prime := ⟨hp⟩
  exact Short.product C ho r s a _ (Nat.clog p (2*r)) ha hr
    (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos r))
    (divisor_coprime hp co hd)
    ((tau_bound r s).trans (Nat.le_pow_clog hp.one_lt _)) le_rfl

theorem block_clip (C : Table p) (hp : p.Prime) (ho : 3 ≤ p) {r a L : ℕ} (hr : 0 < r) (ha : 0 < a) (co : r.Coprime p)
    (hL : SetPeriod (r*p^a) L) :
    SetPeriod (r*p^a) (ordCompl[p] L * p^(Nat.clog p (2*r)+Cube.need a)) := by
  have hm := (Nat.one_lt_pow ha.ne' hp.one_lt).trans_le
    (Nat.le_mul_of_pos_left _ hr)
  exact (setPeriod_iff hm).mpr
    ((block_amplifies C hp ho hr ha co).clip hp hr co hm ((setPeriod_iff hm).mp hL))

theorem block_period (C : Table p) (hp : p.Prime) (ho : 3 ≤ p) (a : ℕ) (ha : 0 < a) : SetPeriod (p^a) (p^(5*a/2)) := by
  have hm := Nat.one_lt_pow ha.ne' hp.one_lt
  have ht : SetPeriod (1*p^a) (period (p^a)) := by
    rw [one_mul,setPeriod_iff hm]
    exact ⟨period_pos _,fun n hn => periodic _ n hm hn⟩
  have h := block_clip C hp ho Nat.one_pos ha (Nat.coprime_one_left p) ht
  rw [one_mul,period,Nat.primeFactors_prime_pow ha.ne' hp,Finset.prod_singleton,
    Nat.ordCompl_self_pow hp, one_mul,mul_one,Nat.clog_eq_one le_rfl hp.two_le,
    show 1+Cube.need a = 5*a/2 by unfold Cube.need; omega] at h
  exact h


def ternary : Table 3 where
  data := #[0,36,18,75,9,57,21,24,3]
  pairs := by decide +kernel
  triples := by decide +kernel

theorem three_period (a : ℕ) (ha : 0 < a) : SetPeriod (3^a) (3^(5*a/2)) :=
  block_period ternary (by decide) (by decide) a ha

theorem width27 : exactFormula 27 = 2187 := by
  have hm : 1 < 27 := by decide
  obtain ⟨h,least⟩ := all_widths _ hm
  have he : (27:ℕ).factorization 3 = 3 :=
    Nat.factorization_pow_self (n:=3) (by decide : Nat.Prime 3)
  have lo := odd_power_dvd hm (by decide : Nat.Prime 3) (by decide) (by rw [he]; decide) h.1
  rw [he] at lo
  exact Nat.dvd_antisymm (least _ (three_period 3 (by decide))) lo

theorem width27_iff : SetPeriod 27 M ↔ 0 < M ∧ 2187 ∣ M := by
  rw [period_iff_formula_dvd (by decide : 1 < 27),width27]

#print axioms ternary
#print axioms three_period
#print axioms width27_iff

end Torus.Short
