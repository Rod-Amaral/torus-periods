import TorusFiveUniversalBase
namespace Torus.Ovals
open Extension
variable {m n p q r s a b T : ℕ}

theorem Detects.restore (h : Detects m p T) (hm : 1<m) (hp : p.Prime) (ht : 0<T)
    (large : 2*m<p) (range : ∀ q ∈ m.primeFactors, Linear.Range q p) :
    IsPeriod (m*p) (T*p^2) := by
  have pos : 0<m := by omega
  have cp := Nat.coprime_of_lt_prime pos.ne' (by omega) hp
  have base := (setPeriod_iff hm).mp (h.base hm hp ht large range)
  have size := hm.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have reduce (n : ℕ) (hn : 0<n) :
      tau (m*p) n = tau (m*p) (n.gcd (T*p^2)) := by
    let s := ordCompl[p] n
    have hs : 0<s := Nat.ordCompl_pos p hn.ne'
    have co : p.Coprime s := Nat.coprime_ordCompl hp hn.ne'
    have de : s*p^(n.factorization p)=n := Nat.div_mul_cancel (Nat.ordProj_dvd n p)
    have cg := co.of_dvd_right (Nat.gcd_dvd_left s T)
    have hg := Nat.gcd_pos_of_pos_left T hs
    have low (r : ℕ) (hr : 0<r) (cop : p.Coprime r) : tau (m*p) r = tau m r := by
      rw [transpose_tau (Nat.mul_pos pos hp.pos) hr,strip _ _ _ hr pos hp.pos
          (cop.symm.mul_left cp.symm),transpose_tau hr pos]
    apply le_antisymm _ (mono_height size (Nat.gcd_pos_of_pos_left _ hn) (Nat.gcd_dvd_left _ _))
    have step {b : ℕ} (le : b≤n.factorization p) (top : b≤2) :
        tau (m*p) (s.gcd T*p^b) ≤ tau (m*p) (n.gcd (T*p^2)) := by
      apply mono_height size (Nat.mul_pos hg (Nat.pow_pos hp.pos))
      exact Nat.dvd_gcd ((Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (pow_dvd_pow _ le)).trans
        (dvd_of_eq de)) (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (pow_dvd_pow _ top))
    conv => lhs; arg 2; rw [← de]
    rcases (show n.factorization p=0 ∨ n.factorization p=1 ∨ 2≤n.factorization p by omega)
      with eq|eq|le
    · have a := step (b:=0) (by omega) (by decide)
      rw [eq,pow_zero,mul_one,low s hs co,base.reduce hm hs]
      rwa [pow_zero,mul_one,low _ hg cg] at a
    · rw [eq,pow_one,h s hs co]
      simpa only [pow_one] using step (b:=1) (by omega) (by decide)
    have a := step le le_rfl
    rw [big_prime hp pos hs (cp.symm.mul_left co.symm) large le,base.reduce hm hs]
    rwa [big_prime hp pos hg (cp.symm.mul_left cg.symm) large le_rfl] at a
  refine ⟨Nat.mul_pos ht (Nat.pow_pos hp.pos),fun n hn => ?_⟩
  rw [reduce _ (Nat.add_pos_left hn _),Nat.gcd_add_self_left,←reduce n hn]

theorem detects_of_period (hm : 1<m) (hp : p.Prime)
    (per : IsPeriod (m*p) (T*p^2)) : Detects m p T := by
  intro n hn co
  have e := per.reduce (hm.trans_le (Nat.le_mul_of_pos_right _ hp.pos)) (Nat.mul_pos hn hp.pos)
  rwa [sq,←mul_assoc T,Nat.gcd_mul_right,co.gcd_mul_right_cancel_right] at e

theorem single_layer (hm : 1<m) (hp : p.Prime) (ht : 0<T)
    (large : 2*m<p) (range : ∀ q ∈ m.primeFactors, Linear.Range q p) :
    SetPeriod (m*p) (T*p^2) ↔ Detects m p T := by
  rw [setPeriod_iff (hm.trans_le (Nat.le_mul_of_pos_right _ hp.pos))]
  exact ⟨detects_of_period hm hp,fun h => h.restore hm hp ht large range⟩

#print axioms single_layer
end Torus.Ovals
