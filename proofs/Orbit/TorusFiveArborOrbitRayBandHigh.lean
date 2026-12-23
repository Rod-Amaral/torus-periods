import TorusFiveArborOrbitRayBandSides
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem long_trim (P:p.Prime) (Q:q.Prime) (big:2<q) (large:12*q+4≤p)
    (high:2*(p+1)≤q^(b+1)) (A:a≤n.factorization 2) (V:b+2≤n.factorization q)
    (hn:0<n) (F:a≤Nat.clog 2 (p+1)):
    q*tau (2*p) (2^a*p)≤tau (2*q*p) (n.gcd (upperLevel q p b)*p):=by
  have K:=one_lt_mul_of_lt_of_le (by omega:1<2*q) P.one_lt.le
  rw [←long_side P Q big large high]
  apply mono_height K (by have :=P.pos;positivity)
  apply Nat.mul_dvd_mul_right
  have C:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr big.ne
  apply Nat.dvd_gcd _
    (Nat.mul_dvd_mul_right (pow_dvd_pow _ F) _)
  exact ((C.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
    ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr A)
    ((Q.pow_dvd_iff_le_factorization hn.ne').mpr V)

theorem upper_steady (Q:q.Prime) (big:17≤q) (P:p.Prime) (large:12*q+4≤p)
    (high:2*(p+1)≤q^(b+1)) (V:last q p b<d):
    Cutoff.Period (2*q*p) d (p^2*upperLevel q p b):=by
  have F:2<q:=by omega
  have K:=one_lt_mul_of_lt_of_le (by omega:1<2*q) P.one_lt.le
  refine Cutoff.Layer.restore ?_ (by omega) P (by omega) (old_width Q big large b)
  intro n hn co
  refine ⟨fun B=>?_,fun B=>B.trans (mono_height K (Nat.mul_pos
    (Nat.gcd_pos_of_pos_left _ hn) P.pos) (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left _ _) _))⟩
  rw [power_strip P Q F hn co] at B
  have L:b+2≤n.factorization q:=by
    by_contra! h
    exact V.not_ge (B.trans (low_side P Q F (by omega) (by omega)))
  have X:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr F.ne
  have Y:Nat.Coprime p q:=(Nat.coprime_primes P Q).mpr (by omega)
  have U:=amplify_bound Q (Nat.mul_pos Nat.prime_two.pos P.pos)
    (Nat.mul_pos (Nat.pow_pos Nat.prime_two.pos) P.pos)
    ((X.mul_left Y).mul_left ((X.pow_left (n.factorization 2)).mul_left Y)) 1 (n.factorization q)
  rw [pow_one,show 2*p*q=2*q*p by ring,
    show 2^n.factorization 2*p*q^n.factorization q=2^n.factorization 2*q^n.factorization q*p by ring] at U
  have D:=B.trans U
  rcases le_total (n.factorization 2) (Nat.clog 2 (p+1)) with J|J
  · exact D.trans (long_trim P Q F large high le_rfl L hn J)
  apply D.trans
  apply le_trans _ (long_trim P Q F large high J L hn le_rfl)
  rw [(second P (by omega)).mpr le_rfl]
  exact Nat.mul_le_mul_left q (primeBound Nat.prime_two P (by omega))


end Torus.Duplex.Ridge.Palette
