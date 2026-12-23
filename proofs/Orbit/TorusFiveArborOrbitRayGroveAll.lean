import TorusFiveArborOrbitRayGroveShape
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


theorem many_prime_factors (k K:ℕ):
    ∃r:ℕ,2≤r ∧ Ordered r ∧ Squarefree r ∧ r.primeFactors.card=k+1 ∧
    ∃q:ℕ,q.Prime ∧ K<q ∧ r<q ∧ ∀N:ℕ,∃p:ℕ,p.Prime ∧ N<p ∧ 2*(r*q)<p ∧
      Squarefree (r*q*p) ∧ (r*q*p).primeFactors.card=k+3 ∧
      (exactFormula (r*q*p)).factorization q=Nat.clog q (p+1)+1 ∧
      Nat.clog q (r*(p+1))=Nat.clog q (p+1)+1 ∧
      q*exactFormula (r*q*p)∣hi (r*q) p ∧ K*exactFormula (r*q*p)<hi (r*q) p:=by
  obtain ⟨r,R,O,S,C⟩:=many_bases k
  obtain ⟨q,Q,G,Z,F⟩:=unbounded_prime R O K
  refine ⟨r,R,O,S,C,q,Q,G,Z,fun N=>?_⟩
  obtain ⟨p,P,B,L,H,E,W⟩:=F 1 Nat.one_pos N
  obtain ⟨D,Y⟩:=product_gap R Q Z Nat.one_pos P L H E W
  rw [pow_one] at D Y L E
  obtain ⟨T,U⟩:=append_prime R S Q Z
  have R':2≤r*q:=R.trans (Nat.le_mul_of_pos_right _ Q.pos)
  obtain ⟨I,X⟩:=append_prime R' T P (by omega)
  have M:1<r*q*p:=one_lt_mul_of_lt_of_le R' P.one_lt.le
  have V:=Nat.mul_lt_mul_of_pos_right G (formula_period _ M).1.1.1
  refine ⟨p,P,B,L,I,by omega,?_,W,D,V.trans_le (Nat.le_of_dvd Y D)⟩
  rw [formula_odd_prime _ Q (by omega),Nat.factorization_pow_self Q] at E
  have :=Nat.clog_pos Q.one_lt (show 1<p+1 by omega)
  omega
end Torus.High
