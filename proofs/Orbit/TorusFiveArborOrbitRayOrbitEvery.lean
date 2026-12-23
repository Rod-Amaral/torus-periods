import TorusFiveArborOrbitRayOrbitFinite
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem cofinite_middle (R:2≤r):
    ∃S:Finset ℕ,S.card≤(guard r).divisors.card ∧
      ∀q:ℕ,q.Prime → r<q → q∉S → ∀N:ℕ,∃p:ℕ,p.Prime ∧ N<p ∧ 2*(r*q)<p ∧
        12*q+4≤p ∧ Nat.clog q (r*(p+1))=Nat.clog q (p+1)+1 ∧
        (exactFormula (r*q*p)).factorization q=Nat.clog q (p+1)+1 ∧
        q*exactFormula (r*q*p)∣hi (r*q) p:=by
  obtain ⟨S,V,G⟩:=simultaneous_powers R
  refine ⟨S,V,fun q Q D U N=>?_⟩
  obtain ⟨p,P,B,L,H,W,F⟩:=G q Q D U 1 N
  obtain ⟨E,J⟩:=F 1 Nat.one_pos le_rfl
  rw [pow_one] at L E J
  refine ⟨p,P,B,L,H,W,?_,J⟩
  rw [formula_odd_prime _ Q (by omega),Nat.factorization_pow_self Q] at E
  have :=Nat.clog_pos Q.one_lt (show 1<p+1 by omega)
  omega

theorem unbounded_any_base (R:2≤r) (K:ℕ):
    ∃q:ℕ,q.Prime ∧ r<q ∧ K<q ∧ ∀N:ℕ,∃p:ℕ,p.Prime ∧ N<p ∧ 2*(r*q)<p ∧
      Nat.clog q (r*(p+1))=Nat.clog q (p+1)+1 ∧
      (exactFormula (r*q*p)).factorization q=Nat.clog q (p+1)+1 ∧
      q*exactFormula (r*q*p)∣hi (r*q) p ∧ K*exactFormula (r*q*p)<hi (r*q) p:=by
  obtain ⟨S,_,G⟩:=cofinite_middle R
  obtain ⟨q,D,Q⟩:=Nat.exists_infinite_primes (r+K+S.sup id+1)
  have U:q∉S:=by
    intro W
    have H:q≤S.sup id:=le_sup (f:=id) W
    omega
  refine ⟨q,Q,by omega,by omega,fun N=>?_⟩
  obtain ⟨p,P,B,L,_,W,E,J⟩:=G q Q (by omega) U N
  have M:1<r*q*p:=one_lt_mul_of_lt_of_le (R.trans (Nat.le_mul_of_pos_right _ Q.pos)) P.one_lt.le
  have H:0<hi (r*q) p:=Nat.mul_pos (Nat.pow_pos P.pos)
    (prod_pos fun _ X=>Nat.pow_pos (Nat.mem_primeFactors.mp X).1.pos)
  exact ⟨p,P,B,L,W,E,J,(Nat.mul_lt_mul_of_pos_right (show K<q by omega)
    (formula_period _ M).1.1.1).trans_le (Nat.le_of_dvd H J)⟩
end Torus.High
