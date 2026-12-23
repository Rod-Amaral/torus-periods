import TorusFiveArborOrbitRaySignalDown
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


/-- Choose a multiple of any higher prime layer in the same period class. -/
theorem revisit (Q:q.Prime) (hs:0<s) (ht:0<T) (b:ℕ):
    ∃k:ℕ,s*q^b ∣ s*q^(T.factorization q)+T*k:=by
  let n:=s*q^(T.factorization q)
  let u:=s*q^b
  have B:0<u:=Nat.mul_pos hs (Nat.pow_pos Q.pos)
  have D:u.gcd T∣n:=by
    apply (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
    apply Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _)
    obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow Q).mp (Nat.gcd_dvd_left (q^b) T)
    rw [hj]
    exact pow_dvd_pow _ ((Q.pow_dvd_iff_le_factorization ht.ne').mp
      (hj ▸ Nat.gcd_dvd_right _ _))
  obtain ⟨x,hx,he⟩:=Nat.chineseRemainder' (n:=u) (m:=T)
    (show 0 ≡ n [MOD u.gcd T] from (Nat.modEq_zero_iff_dvd.mpr D).symm)
  have Y:n ≡ x + n*u*T [MOD T]:=Nat.modEq_add_mul_modulus_iff.mpr he.symm
  have K:n≤x+n*u*T:=by
    exact (Nat.le_mul_of_pos_right n B).trans ((Nat.le_mul_of_pos_right _ ht).trans
      (Nat.le_add_left _ _))
  obtain ⟨k,hk⟩:=(Nat.modEq_iff_dvd' K).mp Y
  have V:u∣x+n*u*T:=
    Nat.dvd_add (Nat.modEq_zero_iff_dvd.mp hx) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  rw [show x+n*u*T=n+T*k by omega] at V
  exact ⟨k,V⟩

def Prior (m T:ℕ):Prop :=
  ∀r v:ℕ,0<r → 1<v → r.Coprime v → m=r*v → IsPeriod r T

theorem Prior.return_le (B:Prior m T) (hn:0<n)
    (H:Saturated m n) (k:ℕ):tau m (n+T*k)≤tau m n:=by
  obtain ⟨q,a,r,Q,A,R,C,E,F⟩:=H
  have Y:=B r (q^a) R (Nat.one_lt_pow A.ne' Q.one_lt) (C.pow_right _) E
  rw [F,E,←Y.multiple hn k]
  exact projection Q R (Nat.add_pos_left hn _) _

end Torus.Indicator
