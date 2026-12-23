import TorusFiveArborOrbitRayBandGap
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


noncomputable def last (q p b:ℕ):=2*tau (q*p) (q^(b+1)*p)

theorem low_side (P:p.Prime) (Q:q.Prime) (big:2<q) (lt:q<p) (V:j≤b+1):
    tau (2*q*p) (2^a*q^j*p)≤last q p b:=by
  have B:Nat.Coprime q 2:=(Nat.coprime_primes Q Nat.prime_two).mpr big.ne'
  have C:Nat.Coprime p 2:=(Nat.coprime_primes P Nat.prime_two).mpr (by omega)
  have D:=amplify_bound Nat.prime_two (Nat.mul_pos Q.pos P.pos) (Nat.mul_pos (Nat.pow_pos Q.pos) P.pos)
    ((B.mul_left C).mul_left ((B.pow_left j).mul_left C)) 1 a
  rw [pow_one,show q*p*2=2*q*p by ring,show q^j*p*2^a=2^a*q^j*p by ring] at D
  exact D.trans (Nat.mul_le_mul_left 2 (mono_height
    (one_lt_mul_of_lt_of_le Q.one_lt P.one_lt.le) (Nat.mul_pos (Nat.pow_pos Q.pos) P.pos)
      (Nat.mul_dvd_mul_right (pow_dvd_pow _ V) _)))

theorem long_side (P:p.Prime) (Q:q.Prime) (big:2<q) (large:12*q+4≤p)
    (high:2*(p+1)≤q^(b+1)):
    tau (2*q*p) (2^a*q^(b+2)*p)=q*tau (2*p) (2^a*p):=by
  have B:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr big.ne
  have C:Nat.Coprime p q:=(Nat.coprime_primes P Q).mpr (by omega)
  have D:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have M:=power_full_iff (b:=2) Q Nat.one_pos
  rw [pow_one,formula_odd_prime _ Q big,Nat.factorization_pow_self Q] at M
  have L:=at_height (a:=1) (b:=2) Q Nat.one_pos P Nat.prime_two.pos (by positivity)
    ((B.mul_left C).mul_left (B.pow_left a)) (D.mul_left (D.pow_left a))
    (by rw [pow_one];omega) high (by rw [pow_one];exact M.mpr le_rfl) 1
  rwa [pow_one,pow_one,show 2*p*q=2*q*p by ring,
    show 2^a*p*q^(2+b)=2^a*q^(b+2)*p by rw [Nat.add_comm 2 b];ring] at L


end Torus.Duplex.Ridge.Palette
