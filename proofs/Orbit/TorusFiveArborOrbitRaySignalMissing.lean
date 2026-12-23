import TorusFiveArborOrbitRaySignalExact
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem saturated_of_large (hm:1<m) (H:IsPeriod m T) (hn:0<n)
    (F:q∈m.primeFactors) (I:T.factorization q≤n.factorization q):Saturated m n:=by
  obtain ⟨Q,D,U⟩:=Nat.mem_primeFactors.mp F
  have R:=Nat.ordCompl_pos q U
  have S:=Nat.ordCompl_pos q hn.ne'
  have A:=Q.factorization_pos_of_dvd U D
  have C:=(Nat.coprime_ordCompl Q U).symm
  have B:=(Nat.coprime_ordCompl Q hn.ne').symm
  have Y:ordCompl[q] m * ordProj[q] m=m:=Nat.div_mul_cancel (Nat.ordProj_dvd m q)
  have Z:ordCompl[q] n * ordProj[q] n=n:=Nat.div_mul_cancel (Nat.ordProj_dvd n q)
  have K:=amplifies_of_period Q R A C (by rwa [Y])
    (show IsPeriod _ T by rwa [Y]) I
  have M:=K.up Q R S (C.mul_left B) (by rwa [Y]) le_rfl
  have E:=strip _ _ _ R S (Nat.pow_pos Q.pos (n:=n.factorization q)) ((C.mul_left B).pow_right _)
  rw [Y,Z] at M
  rw [Z] at E
  exact ⟨q,_,_,Q,A,R,C,Y.symm,by rwa [E]⟩

theorem signal_gcd (hm:1<m) (H:IsPeriod m T) (hn:0<n):
    Saturated m n ↔ Saturated m (n.gcd T):=by
  have G (q a r:ℕ) (Q:q.Prime) (R:0<r) (C:r.Coprime q) (E:m=r*q^a):
      tau m n=q^a*tau r n ↔ tau m (n.gcd T)=q^a*tau r (n.gcd T):=by
    have L:=lower_period R (Nat.pow_pos Q.pos (n:=a)) (C.pow_right _) (by rwa [←E] : IsPeriod (r*q^a) T)
    have J:tau r n=tau r (n.gcd T):=by
      by_cases W:r=1
      · rw [W,one_width hn,one_width (Nat.gcd_pos_of_pos_left _ hn)]
      exact L.reduce (by omega) hn
    rw [H.reduce hm hn,J]
  constructor
  · rintro ⟨q,a,r,Q,A,R,C,E,F⟩
    exact ⟨q,a,r,Q,A,R,C,E,(G _ _ _ Q R C E).mp F⟩
  rintro ⟨q,a,r,Q,A,R,C,E,F⟩
  exact ⟨q,a,r,Q,A,R,C,E,(G _ _ _ Q R C E).mpr F⟩

theorem missing_one (m:ℕ):¬Saturated m 1:=by
  rintro ⟨q,a,r,Q,A,R,C,E,F⟩
  have D:=active Q A R C Nat.one_pos (by rwa [←E])
  exact Q.ne_one (Nat.dvd_one.mp D)

end Torus.Indicator
