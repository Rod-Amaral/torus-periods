import TorusFiveGlobalSelect
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

variable {i v f:Tag q a p}

theorem combined_cost (hq:q.Prime) (odd:2<q) (hp:0<p) (le:p*q≤m) :
    Nat.clog 2 (Nat.clog 2 q)+Nat.clog 2 (Nat.clog q p) ≤ 3+Nat.clog 2 (Nat.clog 2 m) := by
  rcases Nat.eq_or_lt_of_le hp with e|lt
  · subst p
    have := Nat.clog_mono_right 2 (Nat.clog_mono_right 2 (by simpa using le : q≤m))
    simp
    omega
  let c := Nat.clog 2 q
  let z := Nat.clog q p
  have two : 1<c := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using odd)
  have hz : 0<z := Nat.clog_pos hq.one_lt lt
  have len : (c-1)*z ≤ Nat.clog 2 m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    have b : 2^(c-1)≤q := (Nat.pow_pred_clog_lt_self 2 hq.one_lt).le
    exact (Nat.pow_le_pow_left b z).trans ((capped_clog q p hq.one_lt hp).trans
      (le.trans (Nat.le_pow_clog (by decide) m)))
  have cap := Nat.mul_le_mul_right z (show c≤2*(c-1) by omega)
  rw [Nat.mul_assoc] at cap
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_add,pow_add]
  calc
    _ ≤ (c*2)*(z*2) := Nat.mul_le_mul (capped_clog _ c (by decide) (by omega))
      (capped_clog _ z (by decide) hz)
    _ = 2^2*(c*z) := by ring
    _ ≤ 2^3*(2^Nat.clog 2 (Nat.clog 2 m)) := by
      have := Nat.le_pow_clog (by decide:1<2) (Nat.clog 2 m)
      norm_num
      omega

def universalExp (m:ℕ) := max 27 (4*Nat.clog 2 (Nat.clog 2 m)+18)

theorem fast_power (hq:q.Prime) (odd:2<q) (ha:0<a) (hp:0<p)
    (cop:Nat.Coprime q p) (cop₂:Nat.Coprime 2 p)
    (exp:universalExp (q^a*p)≤m) :
    tau (q^a*p) ((q^a*p)^m)=2*(q^a*p) := by
  obtain ⟨k,le,bound,range⟩ := choose_blocks hq odd
  have f := attain (a:=a) hq odd hp cop cop₂ bound range (Nat.le_pow_clog (by decide) p) (under hq p)
  have g : q≤q^a := by simpa using Nat.pow_le_pow_right hq.pos (show 1≤a by omega)
  have c := combined_cost hq odd hp ((Nat.mul_comm p q).le.trans (Nat.mul_le_mul_right _ g))
  have hi := hq.one_lt.trans_le (g.trans (Nat.le_mul_of_pos_right _ hp))
  have pos := hq.pos
  have cp : Nat.clog q p≤Nat.clog 2 (q^a*p) := by
    apply (Nat.clog_le_iff_le_pow hq.one_lt).mpr
    exact (Nat.le_mul_of_pos_left p (Nat.pow_pos hq.pos (n:=a))).trans
      ((Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_left hq.two_le _))
  have small := Nat.clog_mono_right 2 cp
  have dvd : q^(26+(3*a-2))*p^(4*Nat.clog 2 (Nat.clog q p)+1+k+1)∣(q^a*p)^m := by
    rw [mul_pow,←pow_mul]
    unfold universalExp at exp
    apply Nat.mul_dvd_mul <;> apply pow_dvd_pow
    · have h := Nat.mul_le_mul_left a (show 27≤m by omega)
      omega
    omega
  have v := mono_height hi (by positivity) dvd
  rw [f] at v
  exact (tau_bound _ _).antisymm v

#print axioms fast_power
end Torus.PairCode
