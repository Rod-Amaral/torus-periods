import TorusFiveResetBound
import TorusFiveBlockLast
import TorusAll

namespace Torus.Paired
open Pencil
variable {a p : ℕ}

theorem uniform_gap (hp : p.Prime) (pos : 0<a) (big : 19≤p) (inside : p<2*W a) :
    tau (W a*p) (H a*p^2)<2*(W a*p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have pp := hp.pos
  have c := tau_spec (m:=W a*p) (n:=H a*p^2) (by unfold W;positivity) (by unfold H;positivity)
  by_contra! e
  rw [le_antisymm (tau_bound _ _) e] at c
  obtain ⟨f,cap⟩ := c
  exact inside.not_ge ((⟨f,cap⟩ : Board a p).uniform_obstruction pos big)

theorem uniform_jump (hp : p.Prime) (pos : 0<a) (big : 19≤p) (inside : p<2*W a) :
    2<(exactFormula (W a*p)).factorization p := by
  have co := (Nat.coprime_primes Nat.prime_two hp).mpr (show 2<p by omega).ne
  have low : tau (2^(a+1)) (2^0)≤p^(0+1) := by
    rw [pow_zero,one_column (by positivity),pow_one]
    exact (show 2<p by omega).le
  have e := Block.window Nat.prime_two (show 0<a+1 by omega) hp (show 2<p by omega) co low
  have he : heightIndex 2 (a+1)=a+1+a := by
    rw [heightIndex,formula_binary (a+1) (by omega),Nat.factorization_pow_self Nat.prime_two]
    omega
  by_contra! v
  have test := e.mp v (a+1+a) (by omega) he.ge
  have peak : tau (2^(a+1)) (H a)=2*2^(a+1) :=
    (power_full_iff Nat.prime_two (by omega : 0<a+1)).mpr he.le
  rw [peak] at test
  apply (uniform_gap hp pos big inside).ne
  exact test.trans (by unfold W;ring)

theorem uniform_formula (hp : p.Prime) (pos : 0<a) (big : 19≤p) (inside : p<2*W a) (room : 2*W a≤p^2) :
    exactFormula (W a*p)=2^(2*a+Nat.clog 2 (p+1))*p^3 := by
  have opts := Block.binary_options (by omega : 0<a+1) hp (by omega) room
  dsimp only at opts
  rw [show 2*(a+1)-2=2*a by omega] at opts
  apply opts.resolve_left
  intro small
  have co := (Nat.coprime_primes Nat.prime_two hp).mpr (show 2<p by omega).ne
  have v := uniform_jump hp pos big inside
  unfold W at v
  rw [small,Nat.factorization_mul (by positivity) (pow_ne_zero _ hp.ne_zero),add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (co.symm.pow_right _)),
    Nat.factorization_pow_self hp] at v
  omega

theorem uniform_least (hp : p.Prime) (pos : 0<a) (big : 19≤p) (inside : p<2*W a) (room : 2*W a≤p^2) :
    IsLeast {M | SetPeriod (W a*p) M} (2^(2*a+Nat.clog 2 (p+1))*p^3) ∧
    ∀ M, SetPeriod (W a*p) M → 2^(2*a+Nat.clog 2 (p+1))*p^3 ∣ M := by
  rw [← uniform_formula hp pos big inside room]
  exact all_widths _ ((show 2<p by omega).trans_le (show p≤W a*p from Nat.le_mul_of_pos_left _ (by unfold W;positivity)) |>
    lt_trans (by decide : 1<2))

theorem transition (hp : p.Prime) (ha : 0<a) (large : 19≤p) (bound : 2*2^a≤p^2) :
    exactFormula (2^a*p) =
      2^(2*a-2+Nat.clog 2 (p+1))*p^(if p<2*2^a then 3 else 2) := by
  by_cases small : p<2*2^a
  · rw [ite_eq_left small]
    cases a with
    | zero => omega
    | succ a =>
      have pos : 0<a := by by_contra! h;rw [show a=0 by omega] at small;norm_num at small;omega
      rw [show 2*(a+1)-2=2*a by omega]
      exact uniform_formula hp pos large small bound
  rw [ite_eq_right small]
  have no : p≠2*2^a := by
    intro e
    have d : 2∣p := by rw [e];exact dvd_mul_right _ _
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp d
    omega
  exact formula_binary_prime ha hp (by omega) (by omega)

theorem transition_iff (hp : p.Prime) (ha : 0<a) (large : 19≤p) (bound : 2*2^a≤p^2)
    (M : ℕ) :
    SetPeriod (2^a*p) M ↔ 0<M ∧
      2^(2*a-2+Nat.clog 2 (p+1))*p^(if p<2*2^a then 3 else 2) ∣ M := by
  have hm := (Nat.one_lt_pow ha.ne' Nat.prime_two.one_lt).trans_le
    (Nat.le_mul_of_pos_right (2^a) hp.pos)
  rw [period_iff_formula_dvd hm,transition hp ha large bound]

theorem width2432 : IsLeast {M | SetPeriod 2432 M} 899022848 ∧
    ∀ M, SetPeriod 2432 M → 899022848 ∣ M := by
  have h := uniform_least (a:=6) (p:=19) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show Nat.clog 2 (19+1)=5 by decide] at h
  exact h

#print axioms uniform_gap
#print axioms uniform_jump
#print axioms uniform_formula
#print axioms uniform_least
#print axioms transition
#print axioms transition_iff
#print axioms width2432
end Torus.Paired
