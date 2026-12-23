import TorusFivePairedObstruction
import TorusFiveBlockLast
import TorusAll

namespace Torus.Paired
open Pencil
variable {a p : ℕ}

theorem gap (hp : p.Prime) (h : Range a p) (inside : p<2*W a) :
    tau (W a*p) (H a*p^2)<2*(W a*p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have pos := hp.pos
  have c := tau_spec (m:=W a*p) (n:=H a*p^2) (by unfold W;positivity) (by unfold H;positivity)
  by_contra! e
  rw [le_antisymm (tau_bound _ _) e] at c
  obtain ⟨f,cap⟩ := c
  exact inside.not_ge ((⟨f,cap⟩ : Board a p).obstruction h)

theorem jump (hp : p.Prime) (h : Range a p) (inside : p<2*W a) :
    2<(exactFormula (W a*p)).factorization p := by
  have co := (Nat.coprime_primes Nat.prime_two hp).mpr h.odd.ne
  have low : tau (2^(a+1)) (2^0)≤p^(0+1) := by
    rw [pow_zero,one_column (by positivity),pow_one]
    exact h.odd.le
  have e := Block.window Nat.prime_two (show 0<a+1 by omega) hp h.odd co low
  have he : heightIndex 2 (a+1)=a+1+a := by
    rw [heightIndex,formula_binary (a+1) (by omega),Nat.factorization_pow_self Nat.prime_two]
    omega
  by_contra! v
  have test := e.mp v (a+1+a) (by omega) he.ge
  have peak : tau (2^(a+1)) (H a)=2*2^(a+1) :=
    (power_full_iff Nat.prime_two (by omega : 0<a+1)).mpr he.le
  rw [peak] at test
  apply (gap hp h inside).ne
  exact test.trans (by unfold W;ring)

theorem formula (hp : p.Prime) (h : Range a p) (inside : p<2*W a) :
    exactFormula (W a*p)=2^(2*a+Nat.clog 2 (p+1))*p^3 := by
  have big := h.large
  have wide := h.wide
  have room : 2*W a ≤ p^2 := by rw [pow_two];exact Nat.mul_le_mul h.odd.le (by omega)
  have opts := Block.binary_options (by omega : 0<a+1) hp (by omega) room
  dsimp only at opts
  rw [show 2*(a+1)-2=2*a by omega] at opts
  apply opts.resolve_left
  intro small
  have co := (Nat.coprime_primes Nat.prime_two hp).mpr h.odd.ne
  have v := jump hp h inside
  unfold W at v
  rw [small,Nat.factorization_mul (by positivity) (pow_ne_zero _ hp.ne_zero),add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (co.symm.pow_right _)),
    Nat.factorization_pow_self hp] at v
  omega

theorem least (hp : p.Prime) (h : Range a p) (inside : p<2*W a) :
    IsLeast {M | SetPeriod (W a*p) M} (2^(2*a+Nat.clog 2 (p+1))*p^3) ∧
    ∀ M, SetPeriod (W a*p) M → 2^(2*a+Nat.clog 2 (p+1))*p^3 ∣ M := by
  rw [← formula hp h inside]
  exact all_widths _ (h.odd.trans_le (show p≤W a*p from Nat.le_mul_of_pos_left _ (by unfold W;positivity)) |>
    lt_trans (by decide : 1<2))

theorem width496 : IsLeast {M | SetPeriod 496 M} 61011968 ∧
    ∀ M, SetPeriod 496 M → 61011968 ∣ M := by
  have h := least (a:=3) (p:=31) (by decide) ⟨by decide,by decide,by decide⟩ (by decide)
  rw [show Nat.clog 2 (31+1)=5 by decide] at h
  exact h

theorem cap496 : tau 496 123008<992 :=
  gap (a:=3) (p:=31) (by decide) ⟨by decide,by decide,by decide⟩ (by decide)

#print axioms gap
#print axioms jump
#print axioms formula
#print axioms least
#print axioms width496
#print axioms cap496
end Torus.Paired
