import TorusFivePackCap
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

abbrev vertical (t:ℕ) (i:Group a p) : ℤ := (binary t i).2
abbrev axis (i:Group a p) := i.2.1.val

theorem even_y (h:(2:ℤ)^(d+1)∣vertical t m-vertical t i):
    i.1=m.1 ∧ (2:ℤ)^d∣Cell a t m-Cell a t i:=by
  have two: (2:ℤ)∣vertical t m-vertical t i:=(dvd_pow_self _ (Nat.succ_ne_zero d)).trans h
  change (2:ℤ)∣(m.1.val+2*Cell a t m)-(i.1.val+2*Cell a t i) at two
  have eq:i.1=m.1:=Fin.ext (by omega)
  refine ⟨eq,?_⟩
  change (2:ℤ)^(d+1)∣(m.1.val+2*Cell a t m)-(i.1.val+2*Cell a t i) at h
  rwa [eq,add_sub_add_left_eq_sub,←mul_sub,pow_succ',
    Int.mul_dvd_mul_iff_left (by decide:(2:ℤ)≠0)] at h

theorem down_y (big:p≤2^t) (h:(2:ℤ)^(2*k)∣vertical t m-vertical t i) :
    (2:ℤ)^k∣(axis m:ℤ)-axis i:=by
  by_cases z:k=0
  · rw [z];simp
  rw [show 2*k=2*k-1+1 by omega] at h
  have q:=(unpack_bits i.2.1.isLt m.2.1.isLt (i.2.2.isLt.trans_le big)
    (m.2.2.isLt.trans_le big) (even_y h).2).1
  rwa [show (2*k-1+1)/2=k by omega] at q

theorem up_y (big:p≤2^t) (h:(2:ℤ)^(2*k+1)∣vertical t m-vertical t i)
    (x:(2:ℤ)^(k+1)∣(axis m:ℤ)-axis i):
    (2:ℤ)^(2*k+2)∣vertical t m-vertical t i:=by
  obtain ⟨eq,y⟩:=even_y h
  have q:=(unpack_bits i.2.1.isLt m.2.1.isLt (i.2.2.isLt.trans_le big)
    (m.2.2.isLt.trans_le big) y).2
  have g : (2:ℤ)^(2*k+1)∣Cell a t m-Cell a t i:= by
    apply weave_deep
    · rw [show (2*k+1+1)/2=k+1 by omega];exact x
    rw [show (2*k+1)/2=2*k/2 by omega]
    exact q
  change (2:ℤ)^(2*k+2)∣(m.1.val+2*Cell a t m)-(i.1.val+2*Cell a t i)
  rw [eq,add_sub_add_left_eq_sub,←mul_sub,pow_succ']
  exact mul_dvd_mul_left _ g

#print axioms down_y
#print axioms up_y
end Torus.Interleave
