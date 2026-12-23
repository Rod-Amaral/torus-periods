import TorusFiveTwice
import TorusFiveArborOrbitRayBandSeen
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


theorem sample_eq (Q:q.Prime) (big:17≤q) (P:p.Prime) (large:12*q+4≤p)
    (lo:q^b<p+1) (high:2*(p+1)≤q^(b+1)):
    Cutoff.Slice (2*q) p (2*q*(p+1)) r ↔ 0<r ∧ upperLevel q p b∣r:=by
  have C:Nat.Coprime (2*q) p:= (Nat.coprime_of_lt_prime (by omega:2*q≠0) (by omega) P).symm
  have K (k:ℕ):tau (2*q*p) (p+p^2*k)≤2*q*(p+1):=by
    have V:Nat.Coprime (1+p*k) p:=by
      have e:1 ≡ 1+p*k [MOD p]:=(Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by simp)
      rw [Nat.Coprime,←e.gcd_eq,Nat.gcd_one_left]
    rw [show p+p^2*k=(1+p*k)*p by ring]
    exact plane_bound P (by omega) (by omega) (C.mul_left V) (by omega)
  have L (k:ℕ):2*q*(p+1)≤tau (2*q*p) (p+p^2*k) ↔
      tau (2*q*p) (p+p^2*k)=2*q*(p+1):=⟨fun h=>le_antisymm (K k) h,fun h=>h.ge⟩
  rw [upperLevel,←power_peak P Q (by omega) large lo high]
  unfold Cutoff.Slice CrestPeriod
  simp only [L]

theorem old_width (Q:q.Prime) (big:17≤q) (large:12*q+4≤p) (b:ℕ):
    SetPeriod (2*q) (upperLevel q p b):=by
  rw [twice_prime_iff Q,upperLevel,twicePeriod,ite_eq_right (by omega:q≠3),
    ite_eq_right (by omega:¬q≤5),ite_eq_right (by omega:¬q≤7),
    ite_eq_right (by omega:¬q≤13)]
  exact ⟨by positivity, Nat.mul_dvd_mul
    (pow_dvd_pow _ (Nat.clog_mono_right _ (by omega))) (pow_dvd_pow _ (by omega))⟩

theorem upper_pass (Q:q.Prime) (big:17≤q) (P:p.Prime) (large:12*q+4≤p)
    (lo:q^b<p+1) (high:2*(p+1)≤q^(b+1)):
    Cutoff.Period (2*q*p) (2*q*(p+1)) (p^2*upperLevel q p b):=by
  apply (Cutoff.slice_iff (by omega) P (by omega) (old_width Q big large b)).mp
  exact (sample_eq Q big P large lo high).mpr ⟨by unfold upperLevel;positivity,dvd_rfl⟩


end Torus.Duplex.Ridge.Palette
