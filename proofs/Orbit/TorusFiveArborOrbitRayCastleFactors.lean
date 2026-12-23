import TorusFiveArborOrbitRayCastle
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


theorem needs (Q:q.Prime) (P:p.Prime) (hr:0<r) (A:0<a) (D:q^a∣r)
    (wide:129*(d/(r/q^a)+8*q^a)+257≤p)
    (height:k≤(exactFormula (q^a)).factorization q+(Nat.clog q (p+1-d/(r/q^a))-1)):
    Compels r p d (q^k):=by
  intro s N C T
  have B:=shrunk hr P.pos N D (Nat.pow_pos Q.pos) T
  rw [reduce Q P N (C.of_dvd_left (dvd_mul_left ..))] at B
  have :=Nat.le_self_pow A.ne' q
  have :=Nat.zero_le (d/(r/q^a))
  exact (Q.pow_dvd_iff_le_factorization N.ne').mpr
    (height.trans (direct_power_required Q A P (by omega) wide B))

theorem Compels.mul (C:Compels r p d x) (B:Compels r p d y) (V:x.Coprime y):
    Compels r p d (x*y):=by
  intro s N S T
  exact V.mul_dvd_of_dvd_of_dvd (C s N S T) (B s N S T)

theorem compel_all (P:p.Prime) (hr:0<r) (U:0<h)
    (F:∀q∈h.primeFactors,∃a:ℕ,0<a ∧ q^a∣r ∧
      129*(d/(r/q^a)+8*q^a)+257≤p ∧
      h.factorization q≤(exactFormula (q^a)).factorization q+(Nat.clog q (p+1-d/(r/q^a))-1)):
    Compels r p d h:=by
  intro s N S T
  apply (Nat.factorization_le_iff_dvd U.ne' N.ne').mp
  intro q
  by_cases Q:q.Prime
  · by_cases D:q∣h
    · obtain ⟨_,A,X,W,H⟩:=F q (Nat.mem_primeFactors.mpr ⟨Q,D,U.ne'⟩)
      exact (Q.pow_dvd_iff_le_factorization N.ne').mp (needs Q P hr A X W H s N S T)
    rw [Nat.factorization_eq_zero_of_not_dvd D]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ Q]
  exact Nat.zero_le _
end Torus.High
