import TorusFiveArborOrbitRaySignal
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem restrict (hm:0<m) (hn:0<n) (hv:0<v)
    (C:m.Coprime v) (V:n.Coprime v):
    Saturated (m*v) n ↔ Saturated m n:=by
  constructor
  · rintro ⟨q,a,r,Q,A,R,X,E,F⟩
    have D:q∣n:=active Q A R X hn (by rw [←E];exact F)
    have Y:Nat.Coprime (q^a) v:=(V.of_dvd_left D).pow_left _
    have W:q^a∣m:=Y.dvd_of_dvd_mul_right (by rw [E];exact dvd_mul_left ..)
    obtain ⟨u,U⟩:=W
    have G:m=u*q^a:=U.trans (mul_comm ..)
    have K:r=u*v:=by
      apply (Nat.mul_right_inj (Nat.pow_pos Q.pos (n:=a)).ne').mp
      rw [mul_comm (q^a) r,←E,G]
      ring
    have H:0<u:=by rw [G] at hm;exact Nat.pos_of_mul_pos_right hm
    have L:u∣m:=by rw [G];exact dvd_mul_right ..
    subst r
    rw [strip_width hm hn hv C V,strip_width H hn hv (C.of_dvd_left L) V] at F
    exact ⟨q,a,u,Q,A,H,X.of_dvd_left (dvd_mul_right ..),G,F⟩
  rintro ⟨q,a,r,Q,A,R,X,E,F⟩
  have K:q∣m:=by rw [E];exact dvd_mul_of_dvd_right (dvd_pow_self _ A.ne') _
  have W:r∣m:=by rw [E];exact dvd_mul_right ..
  refine ⟨q,a,r*v,Q,A,Nat.mul_pos R hv,X.mul_left (C.of_dvd_left K).symm,
    by rw [E];ring,?_⟩
  rwa [strip_width hm hn hv C V,strip_width R hn hv (C.of_dvd_left W) V]

theorem Repeats.shift (H:Repeats m T) (hn:0<n) (k:ℕ):
    Saturated m (n+T*k) ↔ Saturated m n:=by
  induction k with
  | zero=>simp
  | succ k ih=>rw [Nat.mul_succ,←Nat.add_assoc,H.2 _ (Nat.add_pos_left hn _),ih]

theorem lower_period (hm:0<m) (hv:0<v) (C:m.Coprime v)
    (H:IsPeriod (m*v) T):IsPeriod m T:=by
  by_cases D:m=1
  · subst m
    exact ⟨H.1,fun k hk=>by rw [one_width (Nat.add_pos_left hk _),one_width hk]⟩
  have B:1<m:=by omega
  exact (setPeriod_iff B).mp (coprime_period_left B hv C
    ((setPeriod_iff (B.trans_le (Nat.le_mul_of_pos_right _ hv))).mpr H))

theorem of_full (H:IsPeriod m T):Repeats m T:=by
  refine ⟨H.1,fun n hn=>?_⟩
  have G (q a r:ℕ) (Q:q.Prime) (R:0<r) (C:r.Coprime q) (E:m=r*q^a):
      tau m (n+T)=q^a*tau r (n+T) ↔ tau m n=q^a*tau r n:=by
    have L:=lower_period R (Nat.pow_pos Q.pos (n:=a)) (C.pow_right _) (by rwa [←E] : IsPeriod (r*q^a) T)
    rw [H.2 _ hn,L.2 _ hn]
  constructor
  · rintro ⟨q,a,r,Q,A,R,C,E,F⟩
    exact ⟨q,a,r,Q,A,R,C,E,(G _ _ _ Q R C E).mp F⟩
  rintro ⟨q,a,r,Q,A,R,C,E,F⟩
  exact ⟨q,a,r,Q,A,R,C,E,(G _ _ _ Q R C E).mpr F⟩

end Torus.Indicator
