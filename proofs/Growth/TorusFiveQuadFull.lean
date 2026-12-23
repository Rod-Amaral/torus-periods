import TorusFiveQuadCap
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

theorem quad_full (ha:0<a) (hr:0<r) (cop:Nat.Coprime 6 r) (large:r≤2^t) :
    tau (2^a*r) (2^(2*a-1)*r^t)=2*(2^a*r) :=
  le_antisymm (tau_bound _ _) (le_tau (Nat.mul_pos (by positivity) hr) (quad_cap cop ha large))

theorem quad_threshold (ha:0<a) (hr:0<r) (cop:Nat.Coprime 6 r)
    (large:r≤2^t) (hn:0<n) (dv:r^t∣n) :
    HasSet (2^a*r) n (2*(2^a*r)) ↔ 2^(2*a-1)∣n :=
  reaches ha hr hn (Nat.pow_pos hr) (quad_full ha hr cop large)
    ((Nat.Coprime.of_dvd_left (by decide:2∣6) cop).pow_right _) dv

theorem quad_sample (ha:0<a) (hr:0<r) (cop:Nat.Coprime 6 r) {L:ℕ} (large:r≤2^t) :
    MaxShift (2^a*r) (r^t) L ↔ 0<L ∧ 2^(2*a-1)∣L :=
  sample ha hr ((Nat.Coprime.of_dvd_left (by decide:2∣6) cop).pow_right _)
    (Nat.pow_pos hr) (quad_full ha hr cop large)

theorem five (ha:0<a) (hn:0<n) (dv:125∣n) :
    HasSet (2^a*5) n (2*(2^a*5)) ↔ 2^(2*a-1)∣n :=
  quad_threshold (r:=5) (t:=3) ha (by decide) (by decide) (by decide) hn dv

theorem seven (ha:0<a) (hn:0<n) (dv:343∣n) :
    HasSet (2^a*7) n (2*(2^a*7)) ↔ 2^(2*a-1)∣n :=
  quad_threshold (r:=7) (t:=3) ha (by decide) (by decide) (by decide) hn dv

#print axioms quad_threshold
#print axioms quad_sample
#print axioms five
#print axioms seven
end Torus.Interleave
