import TorusFiveMixSplice
import TorusFiveLargeUpper
namespace Torus.Mix
open Ovals
variable {q a p r s b k i u v:ℕ}

theorem enough (hq:q.Prime) (ha:0<a) (full:tau (q^a) (q^b)=2*q^a)
    (cnt:2≤u) (size:u≤q^(k+1)) : Labels (q^a) (q^(b+k)) u := by
  apply (Tall.label_capacity hq ha cnt).mpr
  exact Nat.add_le_add ((power_full_iff hq ha).mp full)
    (by have := (Nat.clog_le_iff_le_pow hq.one_lt).mpr size;omega)

theorem plane_mix (hp:p.Prime) (odd:2<p) (hr:0<r) (hs:0<s) (ha:0<a) (hq:q.Prime)
    (qr:(r*p*s).Coprime q) (pr:(r*s).Coprime p)
    (cnt:u+v=p+1) (labels:Labels r s (u+v*q^a))
    (other:u*r+v≤q^(k+1)) (full:tau (q^a) (q^b)=2*q^a) :
    tau (r*p*q^a) (s*p*q^(b+k)) = q^a * (r*(p+1)) := by
  have large:2≤u*r+v := by have := Nat.le_mul_of_pos_right u hr;omega
  have W := enough hq ha full large other
  have rt : (r*s).Coprime q := qr.of_dvd_left (Nat.mul_dvd_mul (dvd_mul_right r p) (dvd_refl s))
  have qp : q.Coprime p := (qr.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left p r) s)).symm
  have h := mix ((rt.pow_right a).mul_right (rt.pow_right (b+k))) labels W
  have cp:(r*q^a*(s*q^(b+k))).Coprime p := by
    rw [mul_mul_mul_comm r (q^a)]
    exact pr.mul_left ((qp.pow_left a).mul_left (qp.pow_left (b+k)))
  rw [cnt,←plane p hp odd] at h
  have e := h.product hp.pos hp.pos (Nat.mul_pos hr (Nat.pow_pos hq.pos))
    (Nat.mul_pos hs (Nat.pow_pos hq.pos)) (cp.mul_right cp).symm
  rw [plane p hp odd] at e
  rw [mul_comm r p,mul_comm s p,mul_assoc p r,mul_assoc p s,e]
  ring

#print axioms plane_mix
end Torus.Mix
