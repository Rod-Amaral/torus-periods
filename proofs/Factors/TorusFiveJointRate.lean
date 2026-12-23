import TorusFiveJointFull
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

theorem step (k n:ℕ) : width k (n+1)=width k n+width k n/4 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => exact ih _

theorem grow_four (n:ℕ) : 2*width 4 n ≤ width 4 (n+4) := by
  rw [step,step 4 (n+2),step 4 (n+1),step 4 n]
  have four (n:ℕ) : 4≤width 4 n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [step];omega
  have := four n
  by_cases large:12≤width 4 n
  · omega
  generalize width 4 n = u at *
  interval_cases u <;> decide

theorem grow (n:ℕ) : 4*2^n≤width 4 (4*n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ]
    have := grow_four (4*n)
    omega

def rate (q r:ℕ) := 8*Nat.clog 2 q + 4*Nat.clog 2 (Nat.clog q r)+1

theorem under (hq:q.Prime) (p:ℕ) :
    p≤q^(width 4 (4*Nat.clog 2 (Nat.clog q p))) := by
  apply (Nat.le_pow_clog hq.one_lt p).trans
  apply Nat.pow_le_pow_right hq.pos
  have u := Nat.le_pow_clog (by decide : 1<2) (Nat.clog q p)
  have v := grow (Nat.clog 2 (Nat.clog q p))
  omega

theorem all_odd (hq:q.Prime) (odd:2<q) (ha:0<a) (hr:0<r)
    (cop:Nat.Coprime q r) (hm:0<m) (dv:q^(3*a-1)∣m) (dp:r^(rate q r)∣m) :
    HasSet (q^a*r) m (2*(q^a*r)) := by
  apply enough hq odd ha hr cop (Nat.le_pow_clog (by decide : 1<2) q) (under hq r) hm dv
  rwa [show 2*Nat.clog 2 q*4+4*Nat.clog 2 (Nat.clog q r)+1=rate q r by unfold rate;ring]

theorem full_odd (hq:q.Prime) (odd:2<q) (ha:0<a) (hr:0<r) (cop:Nat.Coprime q r) :
    tau (q^a*r) (q^(3*a-1)*r^(rate q r))=2*(q^a*r) := by
  have v := full hq odd ha hr cop (Nat.le_pow_clog (by decide : 1<2) q) (under hq r)
  rwa [show 2*Nat.clog 2 q*4+4*Nat.clog 2 (Nat.clog q r)+1=rate q r by unfold rate;ring] at v

#print axioms grow
#print axioms all_odd
#print axioms full_odd
end Torus.PairCode
