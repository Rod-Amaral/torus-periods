import TorusFiveArborOrbitRayPowerWitness
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

theorem three_primes (Q:q.Prime) (big:17≤q) (P:p.Prime) (Y:q<p):
    Squarefree (2*q*p) ∧ (2*q*p).primeFactors.card=3:=by
  have B:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  have D:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have C:Nat.Coprime q p:=(Nat.coprime_primes Q P).mpr Y.ne
  constructor
  · rw [Nat.squarefree_mul (D.mul_left C),Nat.squarefree_mul B]
    have X (m:ℕ) (H:m.Prime):Squarefree m:=
      (Nat.squarefree_and_prime_pow_iff_prime.mpr H).1
    exact ⟨⟨X _ Nat.prime_two,X _ Q⟩,X _ P⟩
  rw [Nat.primeFactors_mul (by omega) P.ne_zero,factors Q,P.primeFactors]
  simp [show 2≠q by omega,show 2≠p by omega,Y.ne]

theorem large_gap (Q:q.Prime) (big:17≤q) (B:Witness q p a b)
    (L:2*k≤q):
    Squarefree (2*q*p) ∧ (2*q*p).primeFactors.card=3 ∧
    ∃T M:ℕ, IsLeast {r:ℕ|0<r ∧ CrestPeriod q p r} T ∧
      IsLeast {r:ℕ|SetPeriod (2*q*p) r} M ∧ k*(p^2*T)<M:=by
  have J:=three_primes Q big B.prime B.large
  refine ⟨J.1,J.2,_,_,B.peak,B.least,?_⟩
  have H:=Nat.mul_le_mul_right (p^2*(2^(Nat.clog 2 (p+1))*q^(b+2))) L
  rw [mul_assoc] at H
  have :=B.ratio
  omega

end Torus.Duplex.Ridge.Palette
