import TorusFiveDuplexSupply
import TorusFiveThreePrimes
namespace Torus.Duplex
open Ovals Extension
variable {p a b j : ℕ}

def Hit (p a j:ℕ) := tau (6*p) (2^a*3^j*p)=6*(p+1)

theorem co2 (hp:p.Prime) (big:41≤p) (j:ℕ) : (3*p*(3^j*p)).Coprime 2 := by
  have t := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have w : Nat.Coprime 3 2 := by decide
  exact (w.mul_left t).mul_left ((w.pow_left j).mul_left t)

theorem co3 (hp:p.Prime) (big:41≤p) (a:ℕ) : (2*p*(2^a*p)).Coprime 3 := by
  have t := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have w : Nat.Coprime 2 3 := by decide
  exact (w.mul_left t).mul_left ((w.pow_left a).mul_left t)

theorem second (hp:p.Prime) (big:41≤p) :
    tau (2*p) (2^a*p) = 2*(p+1) ↔ Nat.clog 2 (p+1)≤a := by
  have g := Linear.sharp Nat.prime_two Nat.one_pos hp (Or.inr (by omega)) a
  rw [formula_binary 1 Nat.one_pos,Nat.factorization_pow_self Nat.prime_two,pow_one] at g
  have := Nat.clog_pos (by decide:1<2) (show 1<p+1 by omega)
  omega

theorem third (hp:p.Prime) (big:41≤p) :
    tau (3*p) (3^j*p) = 3*(p+1) ↔ Nat.clog 3 (p+1)+1≤j := by
  have g := Linear.sharp Nat.prime_three Nat.one_pos hp (Or.inr (by omega)) j
  rw [pow_one,formula_odd_prime 3 Nat.prime_three (by decide),
    Nat.factorization_pow_self Nat.prime_three] at g
  have := Nat.clog_pos (by decide:1<3) (show 1<p+1 by omega)
  omega

theorem primeBound {q n:ℕ} (hq:q.Prime) (hp:p.Prime) (lo:q<p) :
    tau (q*p) (q^n*p) ≤ q*(p+1) := by
  have co := (Nat.coprime_primes hp hq).mpr lo.ne'
  have g := amplify_bound hq hp.pos hp.pos (co.mul_left co) 1 n
  rwa [pow_one,mul_comm p q,mul_comm p (q^n),plane p hp (hq.two_le.trans_lt lo)] at g

theorem Hit.necessary (h:Hit p a j) (hp:p.Prime) (big:41≤p) :
    Nat.clog 2 (p+1)≤a ∧ Nat.clog 3 (p+1)+1≤j := by
  have x := amplify_bound Nat.prime_two (show 0<3*p by omega) (by have := hp.pos;positivity)
    (co2 hp big j) 1 a
  have y := amplify_bound Nat.prime_three (show 0<2*p by omega) (by have := hp.pos;positivity)
    (co3 hp big a) 1 j
  unfold Hit at h
  rw [pow_one,show 3*p*2=6*p by ring,show 3^j*p*2^a=2^a*3^j*p by ring,h] at x
  rw [pow_one,show 2*p*3=6*p by ring,show 2^a*p*3^j=2^a*3^j*p by ring,h] at y
  rw [←second hp big,←third hp big]
  exact ⟨le_antisymm (primeBound Nat.prime_two hp (by omega)) (by omega),
    le_antisymm (primeBound Nat.prime_three hp (by omega)) (by omega)⟩

theorem cop (hp:p.Prime) (big:41≤p) (a j:ℕ) :
    (6*(2^a*3^j)).Coprime (p*p) := by
  have u := (Nat.coprime_of_lt_prime (n:=6) (by decide) (by omega) hp).symm
  have v := ((u.of_dvd_left (by decide : 2∣6)).pow_left a).mul_left
    ((u.of_dvd_left (by decide : 3∣6)).pow_left j)
  exact (u.mul_left v).mul_right (u.mul_left v)

theorem hit (hp:p.Prime) (big:41≤p)
    (x:p+1≤2^a) (y:p+1≤3^b) (z:3*(p+1)≤2^a+3^b) : Hit p a (b+1) :=
  (plane_iff_labels hp (by omega) (by decide) (by positivity)
    (six_range big) (cop hp big a (b+1))).mpr (supply x y z)

#print axioms Hit.necessary
#print axioms hit
end Torus.Duplex
