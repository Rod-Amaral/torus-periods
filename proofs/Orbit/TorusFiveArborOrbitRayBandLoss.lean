import TorusFiveArborOrbitRayBandHigh
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem scale_down (Q:q.Prime) (D:d≤k) (U:separation q p k):Separated q p d:=by
  refine ⟨by have :=U.1;omega,fun r h V=>?_⟩
  have E:=(Nat.prime_dvd_prime_iff_eq h Q).mp V
  subst r
  rw [Q.factorization_self,pow_one]
  refine ⟨by have :=U.1;omega,?_⟩
  rcases U.2 with H|H
  · have :=Nat.mul_le_mul_left q (show 2*(d+8*q)+4≤2*(k+8*q)+4 by omega)
    exact Or.inl (by omega)
  exact Or.inr (by omega)

theorem sub_top (Q:q.Prime) (big:17≤q) (P:p.Prime) (large:12*q+4≤p)
    (lo:q^b<p+1) (W:separation q p (missed q p b)):
    tau (q*p) (q^(b+1)*p)+(p+1-q^b)≤q*(p+1):=by
  let d:=p-q^b
  have D:d≤missed q p b:=by
    unfold missed d
    exact (Nat.sub_le_sub_right (Nat.le_succ _) _).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have C:Nat.Coprime q p:=(Nat.coprime_primes Q P).mpr (by omega)
  have V:=C.mul_left (C.pow_left (b+1))
  have S:=scale_down Q D W
  let _ : Fact q.Prime:=⟨Q⟩
  by_contra! R
  have J:q*(p+1)≤tau (q*p) (q^(b+1)*p)+d:=by unfold d;omega
  have B:=primary_labels P (Nat.pow_pos Q.pos) S (V.mul_right V) J
  have L:=label_capacity (k:=b+1) Q Nat.one_pos (by have :=S.1;omega:2≤p+1-d)
  rw [pow_one,formula_odd_prime _ Q (by omega),Nat.factorization_pow_self Q] at L
  have T:=L.mp B
  have Y:=(Nat.clog_le_iff_le_pow Q.one_lt (x:=p+1-d) (y:=b)).mp (by omega)
  unfold d at Y
  omega

theorem EdgeData.loss (E:EdgeData q p a b):
    last q p b+2*(p+1-q^b)≤2*q*(p+1):=by
  have :=sub_top E.qprime E.big E.prime E.large E.hi E.W
  unfold last
  rw [mul_assoc]
  omega

theorem EdgeData.starts (E:EdgeData q p a b):
    2*q*q^b≤last q p b:=by
  have :=E.big
  have :=E.large
  have :=minimum_paint E.prime E.qprime (by omega) (by omega) E.low E.hi.le
  unfold last
  rw [mul_assoc]
  omega


end Torus.Duplex.Ridge.Palette
