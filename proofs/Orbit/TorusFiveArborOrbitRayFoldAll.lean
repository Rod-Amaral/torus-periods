import TorusFiveArborOrbitRayFoldUpper
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}

variable {b₀ b₁ u₀ v₀ w₀ h₀ t₀ x₀ y₀ z₀ k₀ D A K:ℕ} {S:Finset ℕ}


theorem Reserve.factor (P:p.Prime) (W:12*m+4≤p)
    (Y:d<p+1) (F:Reserve m p d (p+1+d))
    (Q:q∈m.primeFactors) (G:2≤ordCompl[q] m)
    (J:q^j<m*(p+1)) (H:m*(p+1)≤q^j+d):
    q*exactFormula (m*p)∣hi m p:=by
  obtain ⟨L,D,M⟩:=Nat.mem_primeFactors.mp Q
  have E:ordCompl[q] m*q^m.factorization q=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m q)
  have V:=L.factorization_pos_of_dvd M D
  have B:=Nat.le_of_dvd (show 0<m by omega) D
  have U:=Nat.le_self_pow V.ne' q
  have T:=Nat.le_of_dvd (show 0<m by omega) (Nat.ordProj_dvd m q)
  have X:=Nat.div_le_self m (ordProj[q] m)
  have C:=(Nat.coprime_ordCompl L M).symm
  have A:m.factorization q+1≤j:=by
    by_contra! h
    have :=(Nat.pow_le_pow_right L.pos (by omega:j≤m.factorization q)).trans T
    have :=Nat.mul_le_mul_right (p+1) (show 2≤m by have :=L.two_le;omega)
    omega
  obtain ⟨k,K⟩:=Nat.exists_eq_add_of_le A
  rw [K,add_assoc,add_comm 1] at J H
  have N:2*(ordCompl[q] m*q^m.factorization q)<p:=by rw [E];omega
  have R:=Reserve.applies L V P G C N Y (by rw [E];exact F)
    (k:=k) (by rw [E];exact H)
  have Z:q^(k+1)<ordCompl[q] m*(p+1):=by
    apply Nat.lt_of_mul_lt_mul_left (a:=q^m.factorization q)
    rw [←pow_add,←mul_assoc,mul_comm (q^m.factorization q),E]
    exact J
  have O:=quota_gap G L C V P N (by omega) (by omega) R Z
  rw [E] at O
  exact O.1

def Around (m p d:ℕ):Prop :=
  ∀q∈m.primeFactors,∃j:ℕ,q^j<m*(p+1) ∧ m*(p+1)≤q^j+d

def AllDrop (m p:ℕ):Prop :=
  (∏q∈m.primeFactors,q)*exactFormula (m*p)∣hi m p

theorem Reserve.all_drop (P:p.Prime) (W:12*m+4≤p)
    (Y:d<p+1) (F:Reserve m p d (p+1+d)) (A:Around m p d)
    (M:2≤m) (R:∀q∈m.primeFactors,2≤ordCompl[q] m):AllDrop m p:=by
  have T:∀q∈m.primeFactors,q*exactFormula (m*p)∣hi m p:=by
    intro q Q
    obtain ⟨j,J,H⟩:=A _ Q
    exact F.factor P W Y Q (R q Q) J H
  have L:1<m*p:=P.one_lt.trans_le (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨q,Q⟩:=Nat.exists_prime_and_dvd (show m≠1 by omega)
  obtain ⟨s,S⟩:=(dvd_mul_left _ q).trans (T q (Nat.mem_primeFactors.mpr ⟨Q.1,Q.2,by omega⟩))
  have V:∀l∈m.primeFactors,l^1∣s:=by
    intro l D
    have G:=T _ D
    rw [S,mul_comm l] at G
    rw [pow_one]
    exact (Nat.mul_dvd_mul_iff_left (formula_period _ L).1.1.1).mp G
  have B:=seed_divides (r:=m) (S:=m.primeFactors) (f:=fun _=>1) (le_refl _) V
  simp only [pow_one] at B
  rw [AllDrop,S,mul_comm]
  exact Nat.mul_dvd_mul_left _ B

end Torus.High
