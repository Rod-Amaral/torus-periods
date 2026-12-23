import TorusFiveQuadHybrid
import TorusFivePackPeriod
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {m:ℕ}

theorem hybrid_full (ha:0<a) (hr:0<r) (cop:Nat.Coprime 6 r) (large:r≤2^t)
    (pos:0<n) (size:2*t≤extent (2*n-1) l+1) :
    tau (2^a*r) (2^(2*a-1)*r^(l+n))=2*(2^a*r) :=
  le_antisymm (tau_bound _ _) (le_tau (Nat.mul_pos (by positivity) hr) (hybrid_cap cop ha large pos size))

theorem hybrid_threshold (ha:0<a) (hr:0<r) (cop:Nat.Coprime 6 r)
    (large:r≤2^t) (pos:0<n) (size:2*t≤extent (2*n-1) l+1) (hm:0<m) (dv:r^(l+n)∣m) :
    HasSet (2^a*r) m (2*(2^a*r)) ↔ 2^(2*a-1)∣m :=
  reaches ha hr hm (Nat.pow_pos hr) (hybrid_full ha hr cop large pos size)
    ((Nat.Coprime.of_dvd_left (by decide:2∣6) cop).pow_right _) dv

theorem hybrid_sample (ha:0<a) (hr:0<r) (cop:Nat.Coprime 6 r) {L:ℕ} (large:r≤2^t)
    (pos:0<n) (size:2*t≤extent (2*n-1) l+1) :
    MaxShift (2^a*r) (r^(l+n)) L ↔ 0<L ∧ 2^(2*a-1)∣L :=
  sample ha hr ((Nat.Coprime.of_dvd_left (by decide:2∣6) cop).pow_right _)
    (Nat.pow_pos hr) (hybrid_full ha hr cop large pos size)

theorem hybrid37 (ha:0<a) (hr:0<r) (cop:Nat.Coprime 6 r)
    (large:r≤2^37) (hm:0<m) (dv:r^10∣m) :
    HasSet (2^a*r) m (2*(2^a*r)) ↔ 2^(2*a-1)∣m :=
  hybrid_threshold (n:=4) (l:=6) ha hr cop large (by decide) (by decide) hm dv

#print axioms hybrid_threshold
#print axioms hybrid_sample
#print axioms hybrid37
end Torus.Interleave
