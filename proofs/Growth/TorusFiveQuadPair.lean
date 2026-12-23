import TorusFiveQuadBits
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

theorem first_pair (big:p≤2^t) (B:OnGrid t i m o)
    (close:(2:ℤ)^(2*k+1)∣vertical t m-vertical t i)
    (far:OrderAt (2*k) (vertical t o-vertical t i)):
    (2:ℤ)^(2*k+2)∣vertical t m-vertical t i:=by
  apply up_y big close
  by_cases le:a≤k
  · have x:=down_y big ((pow_dvd_pow _ (Nat.le_succ (2*k))).trans close)
    have h:axis i=axis m:=(mod_nat.mp ((pow_dvd_pow _ le).trans x)).eq_of_lt_of_lt
      i.2.1.isLt m.2.1.isLt
    rw [h];simp
  obtain ⟨X,Y,Z,W,vx,vy,vz,vw,det⟩:=B
  have ht:=pow_dvd_pow (2:ℤ) (by omega:2*k+1≤2*a-1)
  have f:OrderAt (2*k) W:=⟨(vw.of_dvd (pow_dvd_pow _ (by omega:2*k≤2*a-1))).dvd_iff.mpr far.1,
    fun v=>far.2 ((vw.of_dvd ht).dvd_iff.mp v)⟩
  have dy := (vy.of_dvd ht).dvd_iff.mpr close
  have dz := (vz.of_dvd (pow_dvd_pow _ (by omega:k≤a))).dvd_iff.mpr (down_y big far.1)
  exact (vx.of_dvd (pow_dvd_pow _ (by omega:k+1≤a))).dvd_iff.mp (transfer_gap det f dy dz)

theorem close_col (big:p≤2^t) (im:i≠m) (B:OnGrid t i m o)
    (pair:(2:ℤ)^(2*k+2)∣vertical t m-vertical t i)
    (far:(2:ℤ)^(2*k)∣vertical t o-vertical t i)
    (rs:col i=col m) : (2:ℤ)^(2*k+2)∣vertical t o-vertical t i:=by
  have low:=(even_y (d:=2*k+1) pair).1
  have no:¬(2:ℤ)^a∣(axis m:ℤ)-axis i := fun d=>im
    (Prod.ext low (Prod.ext (Fin.ext ((mod_nat.mp d).eq_of_lt_of_lt i.2.1.isLt m.2.1.isLt))
      (Fin.ext rs)))
  have d: (2:ℤ)^(k+1)∣(axis m:ℤ)-axis i:=by
    rw [show 2*k+2=2*(k+1) by omega] at pair
    exact down_y big pair
  have lt:k+1<a:=lt_of_not_ge (fun e=>no ((pow_dvd_pow _ e).trans d))
  have J:joined a t i.1.val (axis i) (axis m) (col i) o.1.val (axis o) (col o):=by
    have h:mark a t i.1.val (axis m) (col i)=binary t m:=by rw [low,rs];rfl
    change Flat _ _ _ (mark a t i.1.val (axis m) (col i)) _
    rw [h]
    exact B
  exact height J lt d no (down_y big far)

#print axioms first_pair
#print axioms close_col
end Torus.Interleave
