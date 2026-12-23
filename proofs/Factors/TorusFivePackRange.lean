import TorusFivePackCap
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}

theorem compressed_full (ha:0<a) (hr:0<r) (cop:Nat.Coprime 2 r)
    (large:r≤2^t) (size:2*t≤extent 0 k) :
    tau (2^a*r) (2^(2*a-1)*r^(k+1))=2*(2^a*r) :=
  le_antisymm (tau_bound _ _) (le_tau (Nat.mul_pos (by positivity) hr)
    (compressed cop ha large size))

theorem compressed_threshold (ha:0<a) (hr:0<r) (cop:Nat.Coprime 2 r)
    (large:r≤2^t) (size:2*t≤extent 0 k) (hn:0<n) (dv:r^(k+1)∣n) :
    HasSet (2^a*r) n (2*(2^a*r)) ↔ 2^(2*a-1)∣n :=
  reaches ha hr hn (Nat.pow_pos hr) (compressed_full ha hr cop large size) (cop.pow_right _) dv

theorem compressed_sample {L:ℕ} (ha:0<a) (hr:0<r) (cop:Nat.Coprime 2 r)
    (large:r≤2^t) (size:2*t≤extent 0 k) :
    MaxShift (2^a*r) (r^(k+1)) L ↔ 0<L ∧ 2^(2*a-1)∣L :=
  sample ha hr (cop.pow_right _) (Nat.pow_pos hr) (compressed_full ha hr cop large size)

theorem increment (h n:ℕ) : extent h (n+1)=extent h n+span (extent h n) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => exact ih _

theorem double_step (h n:ℕ) : 2*extent h n≤extent h (n+2) := by
  rw [increment,increment h n]
  unfold span
  omega

theorem grows (k:ℕ) : 2*2^k≤extent 0 (2*k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+2=2*k+2+2 by omega,pow_succ]
    have := double_step 0 (2*k+2)
    omega

def shortBudget (r:ℕ) := r^(2*Nat.clog 2 (Nat.clog 2 r)+3)

theorem log_bound (r:ℕ) :
    2*Nat.clog 2 r≤extent 0 (2*Nat.clog 2 (Nat.clog 2 r)+2) :=
  (Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide : 1<2) _)).trans (grows _)

theorem short_threshold (ha:0<a) (hr:0<r) (cop:Nat.Coprime 2 r)
    (hn:0<n) (dv:shortBudget r∣n) :
    HasSet (2^a*r) n (2*(2^a*r)) ↔ 2^(2*a-1)∣n :=
  compressed_threshold ha hr cop (Nat.le_pow_clog (by decide) _) (log_bound r) hn dv

theorem short_sample {L:ℕ} (ha:0<a) (hr:0<r) (cop:Nat.Coprime 2 r) :
    MaxShift (2^a*r) (shortBudget r) L ↔ 0<L ∧ 2^(2*a-1)∣L :=
  compressed_sample ha hr cop (Nat.le_pow_clog (by decide) _) (log_bound r)

#print axioms compressed_threshold
#print axioms compressed_sample
#print axioms grows
#print axioms short_threshold
#print axioms short_sample
end Torus.Interleave
