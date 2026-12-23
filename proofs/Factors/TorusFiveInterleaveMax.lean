import TorusFiveInterleaveGeneric
import TorusFiveStretchWidth
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w : ℕ} {f:ℕ → ℤ}

def budget (r:ℕ) := r^(2*Nat.clog 2 r+1)

theorem needed (ha:0<a) (hr:0<r) (hn:0<n)
    (best:tau (2^a*r) n=2*(2^a*r)) : 2^(2*a-1) ∣ n := by
  have big := Nat.one_lt_pow ha.ne' (by decide : 1<2)
  have size := tau_mul_upper (by positivity : 0<2^a) hn hr
  rw [best,show 2*(2^a*r)=r*(2*2^a) by ring] at size
  have eq := le_antisymm (tau_bound (2^a) n) (Nat.le_of_mul_le_mul_left size hr)
  have per := (formula_period _ big).1.1
  rw [formula_binary a ha] at per
  have red := per.reduce big hn
  obtain ⟨b,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right n (2^(2*a-1)))
  rw [eq,h] at red
  have low := full_lower Nat.prime_two ha red.symm
  simp only [floorExp,↓reduceIte] at low
  exact (pow_dvd_pow _ low).trans (h ▸ Nat.gcd_dvd_left n (2^(2*a-1)))

theorem reaches (ha:0<a) (hr:0<r) (hn:0<n) (start:0<s)
    (yes:tau (2^a*r) (2^(2*a-1)*s)=2*(2^a*r)) (co:Nat.Coprime 2 s) (dv:s∣n) :
    HasSet (2^a*r) n (2*(2^a*r)) ↔ 2^(2*a-1)∣n := by
  have big := (Nat.one_lt_pow ha.ne' (by decide : 1<2)).trans_le (Nat.le_mul_of_pos_right _ hr)
  have eq : HasSet (2^a*r) n (2*(2^a*r)) ↔ tau (2^a*r) n=2*(2^a*r) :=
    ⟨fun h => le_antisymm (tau_bound _ _) ((tau_isGreatest big hn).2 h),
      fun e => e ▸ (tau_isGreatest big hn).1⟩
  rw [eq]
  refine ⟨needed ha hr hn,?_⟩
  intro hd
  refine le_antisymm (tau_bound _ _) ?_
  have gain := mono_height big (Nat.mul_pos (by positivity) start)
    ((co.pow_left (2*a-1)).mul_dvd_of_dvd_of_dvd hd dv)
  rwa [yes] at gain

theorem threshold (ha:0<a) (hr:0<r) (odd:Nat.Coprime 2 r) (hn:0<n) (dv:budget r∣n) :
    HasSet (2^a*r) n (2*(2^a*r)) ↔ 2^(2*a-1)∣n :=
  reaches ha hr hn (Nat.pow_pos hr) (any_odd hr odd ha) (odd.pow_right _) dv

theorem threshold_prime (ha:0<a) (hp:p.Prime) (odd:2<p) (hn:0<n)
    (dv:p^(Nat.clog 2 p+2)∣n) :
    HasSet (2^a*p) n (2*(2^a*p)) ↔ 2^(2*a-1)∣n :=
  reaches ha hp.pos hn (Nat.pow_pos hp.pos) (full hp odd ha)
    (((Nat.coprime_primes Nat.prime_two hp).mpr odd.ne).pow_right _) dv

#print axioms needed
#print axioms threshold
#print axioms threshold_prime
end Torus.Interleave
