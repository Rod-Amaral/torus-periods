import TorusFivePrimeBranch

/-! A density estimate without any threshold on the original size. -/
namespace Torus.PrimeBudget
variable {p a h k : ℕ}

theorem ceiling (hp : p.Prime) (ha : 0<a) (lo : p^a ≤ k)
    (over : h*(p^a-p^(a-1))+p^(a-1) < cost p a (k-p^a)) :
    tau (p^a) (p^(a+h)) ≤ k := by
  have pp := hp.pos
  by_contra! gt
  let m := tau (p^a) (p^(a+h))
  change k<m at gt
  have cap : HasCap (p^a) (p^(a+h)) m := tau_spec (by positivity) (by positivity)
  have pay := bound hp ha cap (by omega)
  have low := monotone (n:=k-p^a) (m:=m-p^a-1) pp a (by omega)
  omega

theorem density (hp : p.Prime) (ha : 0<a) (h : ℕ) :
    (a*(p-1)+1)*(tau (p^a) (p^(a+h))-p^a) ≤ (h*(p-1)+2)*p^a := by
  have pp := hp.pos
  let m := tau (p^a) (p^(a+h))
  change (a*(p-1)+1)*(m-p^a) ≤ _
  by_cases big : p^a<m
  · have cap : HasCap (p^a) (p^(a+h)) m := tau_spec (by positivity) (by positivity)
    have pay := Nat.mul_le_mul_left p (bound hp ha cap big)
    have l := linear pp a (m-p^a-1)
    rw [show m-p^a-1+1=m-p^a by omega] at l
    have e : p*p^(a-1)=p^a := by rw [←pow_succ',Nat.sub_add_cancel ha]
    rw [mul_add,mul_left_comm p h,Nat.mul_sub,e] at pay
    have r : p*p^a-p^a=(p-1)*p^a := by rw [Nat.sub_mul,one_mul]
    rw [r] at pay
    rw [add_mul (h*(p-1)) 2,two_mul,mul_assoc h]
    omega
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt big),mul_zero]
  exact Nat.zero_le _

theorem square (hp : p.Prime) (ha : 0<a) :
    (a*(p-1)+1)*(tau (p^a) (p^a)-p^a) ≤ 2*p^a := by
  simpa using density hp ha 0

#print axioms ceiling
#print axioms density
#print axioms square
end Torus.PrimeBudget
