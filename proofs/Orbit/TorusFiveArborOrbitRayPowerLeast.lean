import TorusFiveArborOrbitRayPowerFormula
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

theorem power_least (P:p.Prime) (Q:q.Prime) (big:17≤q) (large:12*q+4≤p)
    (low:0<b) (hi:q^b<p+1) (W:separation q p (missed q p b)) (Z:failAt q p a b)
    (high:2*(p+1)≤q^(b+1)) (room:q*(p+1)≤2^(a+1)):
    IsLeast {M|SetPeriod (2*q*p) M} (p^2*(2^(a+1)*q^(b+2))) ∧
    ∀M, SetPeriod (2*q*p) M → p^2*(2^(a+1)*q^(b+2))∣M:=by
  have H:=closed_all_widths (2*q*p) (one_lt_mul_of_lt_of_le (by omega) P.one_lt.le)
  rwa [detFormula_eq,power_formula P Q big large low hi W Z high room] at H

theorem peak_condition (P:p.Prime) (Q:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (hi:q^b<p+1) (high:2*(p+1)≤q^(b+1)):
    tau (2*q*p) (2^a*q^j*p)=2*q*(p+1) ↔ Nat.clog 2 (p+1)≤a ∧ b+2≤j:=by
  constructor
  · intro H
    have X:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
    have Y:Nat.Coprime q p:=(Nat.coprime_primes Q P).mpr (by omega)
    have V:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr odd.ne
    have x:=amplify_bound Nat.prime_two (Nat.mul_pos Q.pos P.pos) (Nat.mul_pos (Nat.pow_pos Q.pos) P.pos)
      ((V.symm.mul_left X.symm).mul_left ((V.symm.pow_left j).mul_left X.symm)) 1 a
    have y:=amplify_bound Q (Nat.mul_pos Nat.prime_two.pos P.pos)
      (Nat.mul_pos (Nat.pow_pos Nat.prime_two.pos) P.pos)
      ((V.mul_left Y.symm).mul_left ((V.pow_left a).mul_left Y.symm)) 1 j
    rw [pow_one,show q*p*2=2*q*p by ring,show q^j*p*2^a=2^a*q^j*p by ring,H,
      mul_assoc 2 q (p+1)] at x
    rw [pow_one,show 2*p*q=2*q*p by ring,show 2^a*p*q^j=2^a*q^j*p by ring,H,
      show 2*q*(p+1)=q*(2*(p+1)) by ring] at y
    have R:=le_antisymm (primeBound Q P (by omega) (n:=j)) (by omega)
    have T:=le_antisymm (primeBound Nat.prime_two P (by omega) (n:=a))
      (Nat.le_of_mul_le_mul_left y Q.pos)
    have M:=Linear.sharp Q Nat.one_pos P (Or.inr large) j
    rw [pow_one,formula_odd_prime q Q odd,Nat.factorization_pow_self Q] at M
    have L:=M.mp R
    have Z:b<Nat.clog q (p+1):=by
      by_contra! h
      exact hi.not_ge ((Nat.clog_le_iff_le_pow Q.one_lt).mp h)
    have :p≠40:=fun e=>(by decide:¬Nat.Prime 40) (e ▸ P)
    exact ⟨(second P (by omega)).mp T,by omega⟩
  rintro ⟨A,B⟩
  have L:j=j-1+1:=by omega
  rw [L]
  exact high_q P Q odd large ((Nat.clog_le_iff_le_pow Nat.prime_two.one_lt).mp A)
    (high.trans (Nat.pow_le_pow_right Q.pos (by omega)))

end Torus.Duplex.Ridge.Palette
