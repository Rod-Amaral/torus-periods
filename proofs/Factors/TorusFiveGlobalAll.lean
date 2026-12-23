import TorusFiveGlobalCost
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

variable {i v f:Tag q a p}

theorem power_full (hm:1<m) (le:universalExp m≤n) : tau m (m^n)=2*m := by
  have hp := Nat.minFac_prime hm.ne'
  have nz : m≠0 := by omega
  have ha := hp.factorization_pos_of_dvd nz (Nat.minFac_dvd m)
  have hc := Nat.coprime_ordCompl hp nz
  have hr := Nat.ordCompl_pos m.minFac nz
  have e := Nat.ordProj_mul_ordCompl_eq_self m m.minFac
  rcases hp.two_le.eq_or_lt with he|odd
  · rw [←he] at ha hc hr e
    have H := primary (n:=n) Nat.prime_two ha hr hc
    have lb := Nat.clog_mono_right 2 (Nat.clog_mono_right 2 (Nat.ordCompl_le m 2))
    unfold universalExp at le
    have h := H (by omega:3≤n) (by unfold rate;rw [show Nat.clog 2 2=1 by decide];omega)
    rw [e] at h
    exact (tau_bound _ _).antisymm ((tau_isGreatest hm (Nat.pow_pos (by omega : 0<m))).2 h)
  have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2∣m from fun d => odd.ne' ((Nat.minFac_eq_two_iff m).mpr d))
  have g := fast_power (m:=n) hp odd ha hr hc (c2.of_dvd_right (Nat.ordCompl_dvd m _))
  rw [e] at g
  exact g le

theorem sufficient (hm:1<m) (d:m^universalExp m∣n) : tau m n=2*m := by
  have v := mono_height hm (Nat.pow_pos (by omega:0<m)) d
  rw [power_full hm le_rfl] at v
  exact (tau_bound _ _).antisymm v

theorem all_widths (hm:1<m) (hn:0<n) (d:m^universalExp m∣n) :
    HasSet m n (2*m) := by
  rw [←sufficient hm d]
  exact (tau_isGreatest hm hn).1

#print axioms power_full
#print axioms sufficient
#print axioms all_widths
end Torus.PairCode
