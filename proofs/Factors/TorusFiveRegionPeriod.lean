import TorusFiveRegionBound
import TorusFiveBlockLast
import TorusAll

namespace Torus.Paired
open Pencil
variable {a p : ℕ}

theorem wide_gap (hp : p.Prime) (pos : 0<a) (big : 20*a+12<p) (inside : p<2*W a) :
    tau (W a*p) (H a*p^2)<2*(W a*p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have pp := hp.pos
  have c := tau_spec (m:=W a*p) (n:=H a*p^2) (by unfold W;positivity) (by unfold H;positivity)
  by_contra! e
  rw [le_antisymm (tau_bound _ _) e] at c
  obtain ⟨f,cap⟩ := c
  exact inside.not_ge ((⟨f,cap⟩ : Board a p).wide_obstruction pos big)

theorem wide_jump (hp : p.Prime) (pos : 0<a) (big : 20*a+12<p) (inside : p<2*W a) :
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
  apply (wide_gap hp pos big inside).ne
  exact test.trans (by unfold W;ring)

theorem wide_formula (hp : p.Prime) (pos : 0<a) (big : 20*a+12<p) (inside : p<2*W a) (room : 2*W a≤p^2) :
    exactFormula (W a*p)=2^(2*a+Nat.clog 2 (p+1))*p^3 := by
  have opts := Block.binary_options (by omega : 0<a+1) hp (by omega) room
  dsimp only at opts
  rw [show 2*(a+1)-2=2*a by omega] at opts
  apply opts.resolve_left
  intro small
  have co := (Nat.coprime_primes Nat.prime_two hp).mpr (show 2<p by omega).ne
  have v := wide_jump hp pos big inside
  unfold W at v
  rw [small,Nat.factorization_mul (by positivity) (pow_ne_zero _ hp.ne_zero),add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (co.symm.pow_right _)),
    Nat.factorization_pow_self hp] at v
  omega

theorem wide_least (hp : p.Prime) (pos : 0<a) (big : 20*a+12<p) (inside : p<2*W a) (room : 2*W a≤p^2) :
    IsLeast {M | SetPeriod (W a*p) M} (2^(2*a+Nat.clog 2 (p+1))*p^3) ∧
    ∀ M, SetPeriod (W a*p) M → 2^(2*a+Nat.clog 2 (p+1))*p^3 ∣ M := by
  rw [← wide_formula hp pos big inside room]
  exact all_widths _ ((show 2<p by omega).trans_le (show p≤W a*p from Nat.le_mul_of_pos_left _ (by unfold W;positivity)) |>
    lt_trans (by decide : 1<2))

set_option maxRecDepth 4096 in
theorem width2105344 : IsLeast {M | SetPeriod 2105344 M} 145810643595821056 ∧
    ∀ M, SetPeriod 2105344 M → 145810643595821056 ∣ M := by
  have h := wide_least (a:=12) (p:=257) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  rw [show Nat.clog 2 (257+1)=9 by decide] at h
  exact h

#print axioms wide_gap
#print axioms wide_jump
#print axioms wide_formula
#print axioms wide_least
#print axioms width2105344
end Torus.Paired
