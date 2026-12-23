import TorusFiveArborDenseHybrid
namespace Torus.Interleave.Denser
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}
variable {i m o:Group a p}

variable {M:ℕ}

theorem odd_threshold (ha:0<a) (hr:0<r) (cop:Nat.Coprime 2 r)
    (large:r≤2^t) (size:2*t≤extent 0 n+1) (hm:0<M) (dv:r^(n+1)∣M) :
    HasSet (2^a*r) M (2*(2^a*r)) ↔ 2^(2*a-1)∣M :=
  reaches ha hr hm (Nat.pow_pos hr) (odd_full cop ha large size) (cop.pow_right _) dv

theorem odd_sample (ha:0<a) (hr:0<r) (cop:Nat.Coprime 2 r) {L:ℕ}
    (large:r≤2^t) (size:2*t≤extent 0 n+1) :
    MaxShift (2^a*r) (r^(n+1)) L ↔ 0<L ∧ 2^(2*a-1)∣L :=
  sample ha hr (cop.pow_right _) (Nat.pow_pos hr) (odd_full cop ha large size)

theorem hybrid_threshold (ha:0<a) (hr:0<r) (cop:Nat.Coprime 6 r)
    (large:r≤2^t) (pos:0<n) (size:2*t≤extent (2*n-1) l+1) (hm:0<M) (dv:r^(l+n)∣M) :
    HasSet (2^a*r) M (2*(2^a*r)) ↔ 2^(2*a-1)∣M :=
  reaches ha hr hm (Nat.pow_pos hr) (hybrid_full ha cop large pos size)
    ((Nat.Coprime.of_dvd_left (by decide:2∣6) cop).pow_right _) dv

theorem hybrid_sample (ha:0<a) (hr:0<r) (cop:Nat.Coprime 6 r) {L:ℕ} (large:r≤2^t)
    (pos:0<n) (size:2*t≤extent (2*n-1) l+1) :
    MaxShift (2^a*r) (r^(l+n)) L ↔ 0<L ∧ 2^(2*a-1)∣L :=
  sample ha hr ((Nat.Coprime.of_dvd_left (by decide:2∣6) cop).pow_right _)
    (Nat.pow_pos hr) (hybrid_full ha cop large pos size)


theorem odd31 (ha:0<a) (hr:0<r) (cop:Nat.Coprime 2 r)
    (large:r≤2^31) (hm:0<M) (dv:r^11∣M) :
    HasSet (2^a*r) M (2*(2^a*r)) ↔ 2^(2*a-1)∣M :=
  odd_threshold (n:=10) ha hr cop large (by decide) hm dv

theorem odd47 (ha:0<a) (hr:0<r) (cop:Nat.Coprime 2 r)
    (large:r≤2^47) (hm:0<M) (dv:r^12∣M) :
    HasSet (2^a*r) M (2*(2^a*r)) ↔ 2^(2*a-1)∣M :=
  odd_threshold (n:=11) ha hr cop large (by decide) hm dv

theorem hybrid47 (ha:0<a) (hr:0<r) (cop:Nat.Coprime 6 r)
    (large:r≤2^47) (hm:0<M) (dv:r^10∣M) :
    HasSet (2^a*r) M (2*(2^a*r)) ↔ 2^(2*a-1)∣M :=
  hybrid_threshold (n:=2) (l:=8) ha hr cop large (by decide) (by decide) hm dv

end Torus.Interleave.Denser
