import TorusFiveGlobalFinish
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

variable {i v f:Tag q a p}

theorem capped_clog (b x:ℕ) (hb:1<b) (hx:0<x) : b^(Nat.clog b x)≤x*b := by
  rcases Nat.eq_or_lt_of_le hx with e|lt
  · subst x
    simpa using hb.le
  have v := Nat.pow_pred_clog_lt_self b lt
  have pos := Nat.clog_pos hb lt
  have e := Nat.mul_le_mul_right b v.le
  rwa [←pow_succ,Nat.pred_eq_sub_one,Nat.sub_add_cancel pos] at e

theorem choose_blocks (hq:q.Prime) (odd:2<q) :
    ∃ k, k ≤ 2*Nat.clog 2 (Nat.clog 2 q)+10 ∧ 2^(extent 0 k/2+1)≤q^26 ∧
      q^16≤2^(extent 0 k/2) := by
  let c := Nat.clog 2 (q^8)
  let t := Nat.clog 2 (Nat.clog 2 q)
  have hc : 0<c := Nat.clog_pos (by decide) (Nat.one_lt_pow (by decide) hq.one_lt)
  have len : c ≤ 8*2^t := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    rw [Nat.mul_comm 8,pow_mul]
    exact Nat.pow_le_pow_left ((Nat.le_pow_clog (by decide : 1<2) q).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide : 1<2) _))) _
  have small : 4*c≤extent 0 (2*(t+4)+2) := by
    apply le_trans _ (grows (t+4))
    rw [pow_add]
    norm_num
    omega
  have exists_k : ∃ k,4*c≤extent 0 k := ⟨_,small⟩
  let k := Nat.find exists_k
  have low : 4*c≤extent 0 k := Nat.find_spec exists_k
  have hi : extent 0 k < 6*c := by
    have pos : 0<k := by
      by_contra! h
      rw [show k=0 by omega,extent] at low
      omega
    have prev : ¬4*c≤extent 0 (k-1) := Nat.find_min exists_k (show k-1<k by omega)
    have step := increment 0 (k-1)
    rw [Nat.sub_add_cancel pos] at step
    unfold span at step
    omega
  have le : k≤2*(t+4)+2 := Nat.find_min' exists_k small
  refine ⟨k,by unfold t at le;omega,?_,?_⟩
  · calc
      _ ≤ 2^(c*3) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (q^8*2)^3 := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (capped_clog 2 _ (by decide) (Nat.pow_pos hq.pos)) _
      _ ≤ q^26 := by
        rw [mul_pow,←pow_mul,show 26=8*3+2 by decide,pow_add]
        exact Nat.mul_le_mul_left _ (le_trans (by decide : 2^3≤3^2) (Nat.pow_le_pow_left odd 2))
  calc
    q^16 = (q^8)^2 := (pow_mul q 8 2)
    _ ≤ (2^c)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ ≤ 2^(extent 0 k/2) := by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms choose_blocks
end Torus.PairCode
