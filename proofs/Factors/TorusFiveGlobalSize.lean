import TorusFiveGlobalRough
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

theorem small_min (hm:1<m) (small:m.minFac≤2^d)
    (wide:8*d+4*Nat.clog 2 (Nat.clog 2 m)+1≤n) :
    HasSet m (m^n) (2*m) := by
  have hp := Nat.minFac_prime hm.ne'
  have nz : m≠0 := by omega
  have cost := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr small
  have len : Nat.clog m.minFac (ordCompl[m.minFac] m) ≤ Nat.clog 2 m :=
    (Nat.clog_le_iff_le_pow hp.one_lt).mpr ((Nat.ordCompl_le m m.minFac).trans
      ((Nat.le_pow_clog (by decide:1<2) m).trans (Nat.pow_le_pow_left hp.two_le _)))
  have ge : 0<d := by
    by_contra! h
    rw [show d=0 by omega,pow_zero] at small
    exact (not_lt.mpr small) hp.one_lt
  have b := primary hp (hp.factorization_pos_of_dvd nz (Nat.minFac_dvd m))
    (Nat.ordCompl_pos _ nz) (Nat.coprime_ordCompl hp nz) (by omega:3≤n)
    (by unfold rate; have := Nat.clog_mono_right 2 len;omega)
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at b

theorem uniform (hm:1<m) (hd:0<d) (big:2*m≤2^(8*d*d))
    (wide:8*d+4*Nat.clog 2 (Nat.clog 2 m)+1≤n) :
    HasSet m (m^n) (2*m) := by
  rcases le_total m.minFac (2^d) with h|h
  · exact small_min hm h wide
  apply rough_full (k:=8*d) hm _ (by omega) (by omega)
  rw [Nat.mul_comm (8*d),pow_mul] at big
  exact big.trans (Nat.pow_le_pow_left h _)

def budget (m:ℕ) := 8*((Nat.log 2 (2*m)/8).sqrt+1) + 4*Nat.clog 2 (Nat.clog 2 m)+1

theorem universal (hm:1<m) : HasSet m (m^budget m) (2*m) := by
  refine uniform hm (Nat.succ_pos (Nat.sqrt (Nat.log 2 (2*m)/8))) ?_ le_rfl
  apply (Nat.lt_pow_succ_log_self (by decide : 1<2) (2*m)).le.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_assoc]
  have := Nat.lt_succ_sqrt (Nat.log 2 (2*m)/8)
  omega

theorem at_multiples (hm:1<m) (_hn:0<n) (big:m^budget m∣n) : tau m n=2*m := by
  have t := (tau_isGreatest hm (Nat.pow_pos (by omega:0<m) (n:=budget m))).2 (universal hm)
  exact (tau_bound _ _).antisymm (t.trans (mono_height hm (Nat.pow_pos (by omega:0<m)) big))

#print axioms universal
#print axioms at_multiples
end Torus.PairCode
