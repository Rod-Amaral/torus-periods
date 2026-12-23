import TorusFiveArborOrbitRaySignalLoss
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem supported_of_dvd (S:Supported m u) (D:n∣u):Supported m n:=
  fun q Q H=>S q Q (H.trans D)

theorem supported_exact (hm:1<m):Supported m (exactFormula m):=
  supported_of_dvd (supported_period m) ((formula_period _ hm).2 _ (working_period hm))

theorem force (hm:1<m) (H:IsPeriod m T) (hn:0<n) (S:Supported m n)
    (F:¬Saturated m n):n*rad m∣T:=
  pass_mul hm (pass hm H S) (mem_exceptions.mpr ⟨dvd_refl _,hn.ne',F⟩)

theorem force_exact (hm:1<m) (hn:0<n) (S:Supported m n)
    (F:¬Saturated m n):n*rad m∣exactFormula m:=
  force hm (formula_period _ hm).1.1 hn S F

theorem canonical (hm:1<m) (H:IsPeriod m u) (S:Supported m u):
    n∈exceptions m u ↔ 0<n ∧ Supported m n ∧ ¬Saturated m n:=by
  constructor
  · intro E
    obtain ⟨D,_,F⟩:=mem_exceptions.mp E
    exact ⟨Nat.pos_of_dvd_of_pos D H.1,supported_of_dvd S D,F⟩
  rintro ⟨N,J,F⟩
  exact mem_exceptions.mpr ⟨(dvd_mul_right ..).trans (force hm H N J F),H.1.ne',F⟩

theorem canonical_eq (hm:1<m) (H:IsPeriod m u) (S:Supported m u):
    exceptions m u=exceptions m (period m):=by
  ext n
  exact (canonical hm H S).trans (canonical hm (working_period hm) (supported_period m)).symm

theorem reduced_eq (hm:1<m) (H:IsPeriod m u) (S:Supported m u):
    exceptions m (u/rad m)=exceptions m u:=by
  have B:Supported m 1:=fun q Q D=>(Q.ne_one (Nat.dvd_one.mp D)).elim
  have D:=force hm H Nat.one_pos B (missing_one m)
  rw [one_mul] at D
  obtain ⟨t,W⟩:=D
  have V:0<t:=Nat.pos_of_mul_pos_left (show 0<rad m*t by rw [←W];exact H.1)
  have Z:u/rad m=t:=by rw [W,Nat.mul_div_cancel_left _ (rad_pos hm)]
  rw [Z]
  ext n
  constructor
  · intro E
    obtain ⟨Y,_,F⟩:=mem_exceptions.mp E
    exact mem_exceptions.mpr ⟨Y.trans (by rw [W];exact dvd_mul_left ..),H.1.ne',F⟩
  intro E
  obtain ⟨N,J,F⟩:=(canonical hm H S).mp E
  have X:=force hm H N J F
  rw [W,mul_comm n,Nat.mul_dvd_mul_iff_left (rad_pos hm)] at X
  exact mem_exceptions.mpr ⟨X,V.ne',F⟩

theorem single (hm:1<m) (H:IsPeriod m (n*rad m)) (S:Supported m n)
    (F:¬Saturated m n):exactFormula m=n*rad m:=
  Nat.dvd_antisymm ((formula_period _ hm).2 _ H)
    (force_exact hm (Nat.pos_of_mul_pos_right H.1) S F)

end Torus.Indicator
