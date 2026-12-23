import TorusFiveInterleavePeriod
import TorusFiveBinaryCeiling
import TorusFiveBlockLast

namespace Torus.Interleave
open BinaryBudget
variable {m a h k p j:ℕ}

theorem price_lower (a m:ℕ) : (a+1)*m ≤ 2*price a m + 2^a := by
  induction a generalizing m with
  | zero => simp [price];omega
  | succ a ih =>
    rw [price,pow_succ]
    have e := ih ((m+1)/2)
    have h : m≤2*((m+1)/2) := by omega
    have d := Nat.mul_le_mul_left a h
    rw [mul_left_comm a 2] at d
    rw [add_mul,one_mul] at e
    rw [add_mul,add_mul,one_mul]
    omega

theorem upper_dense (ha:0<a) (cap:HasCap (2^a) (2^(a+h)) k) (big:3*2^a<2*k) :
    (a+1)*k ≤ 2*(h+2)*2^a := by
  have q := bound ha cap big
  have l := price_lower a ((k+1)/2)
  have f : k≤2*((k+1)/2) := by omega
  have can := Nat.mul_le_mul_left (a+1) f
  rw [mul_left_comm (a+1)] at can
  have half : 2^a=2*2^(a-1) := by rw [←pow_succ',Nat.sub_add_cancel ha]
  have change : 2^a-2^(a-1)=2^(a-1) := by omega
  rw [change] at q
  have eq : 2*(h+2)*2^a=4*(h*2^(a-1))+4*2^(a-1)+2*2^a := by
    conv => lhs;rw [half]
    conv => rhs;rhs;rw [half]
    ring
  omega

theorem penultimate (ha:3≤a) : (a+1)*tau (2^a) (2^(2*a-2)) ≤ 2*a*2^a := by
  let k := tau (2^a) (2^(2*a-2))
  have cap : HasCap (2^a) (2^(a+(a-2))) k := by
    rw [show a+(a-2)=2*a-2 by omega]
    exact tau_spec (by positivity) (by positivity)
  by_cases big:3*2^a<2*k
  · have u := upper_dense (by omega) cap big
    rwa [Nat.sub_add_cancel (by omega : 2≤a)] at u
  have e := Nat.mul_le_mul_left (a+1) (le_of_not_gt big)
  have f := Nat.mul_le_mul_right (2^a) (show (a+1)*3≤2*(2*a) by omega)
  rw [←mul_assoc (a+1) 3,mul_left_comm (a+1) 2] at e
  rw [mul_assoc 2] at f
  exact Nat.le_of_mul_le_mul_left (e.trans f) (by decide)

#print axioms upper_dense
#print axioms penultimate
end Torus.Interleave
