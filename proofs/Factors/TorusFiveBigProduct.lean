import TorusFiveLargeUpper
namespace Torus.Extension
open Finset
variable {m p q : ℕ}

noncomputable def component (m q : ℕ) := (exactFormula (ordProj[q] m)).factorization q

theorem bounds (hm : 0 < m) (hp : p.Prime) (large : 2*m < p)
    (mem : q ∈ m.primeFactors) (range : Linear.Range q p) :
    component m q + (Nat.clog q (p+1)-1) ≤ exponent (m*p) q ∧
    exponent (m*p) q ≤ component m q + (Nat.clog q (ordCompl[q] m * (p+1))-1) := by
  obtain ⟨hq,dq,mz⟩ := Nat.mem_primeFactors.mp mem
  have ha := hq.factorization_pos_of_dvd mz dq
  have hr := Nat.ordCompl_pos q mz
  have cp := Nat.coprime_of_lt_prime mz (show m < p by omega) hp
  have cr := cp.of_dvd_right (Nat.ordCompl_dvd m q)
  have cq := cp.of_dvd_right dq
  have qr := (Nat.coprime_ordCompl hq mz).symm.mul_left cq
  have prod : ordCompl[q] m * ordProj[q] m = m := Nat.div_mul_cancel (Nat.ordProj_dvd m q)
  have big : 2*(ordCompl[q] m * ordProj[q] m) < p := by rwa [prod]
  have low := lower hq ha hp hr qr cr.symm range big
  have high := upper hq ha hp hr qr cr.symm big
  rw [prod] at low high
  have sz := hp.one_lt.trans_le (Nat.le_mul_of_pos_left _ hm)
  obtain ⟨per,least⟩ := formula_period _ sz
  have mem' := Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_of_dvd_left dq p,mul_ne_zero mz hp.ne_zero⟩
  rw [exponent_eq sz per.1 least mem']
  exact ⟨low,high⟩

theorem product (hm : 0 < m) (hp : p.Prime) (large : 2*m < p) :
    exactFormula (m*p) = p^2 * ∏ q ∈ m.primeFactors, q ^ exponent (m*p) q := by
  have nd := Nat.not_dvd_of_pos_of_lt hm (show m < p by omega)
  have nm : p ∉ m.primeFactors := fun h => nd (Nat.mem_primeFactors.mp h).2.1
  have he : (m*p).factorization p = 1 := by
    rw [Nat.factorization_mul hm.ne' hp.ne_zero,add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,hp.factorization_self]
  have comp : ordCompl[p] (m*p) = m := by rw [he,pow_one,Nat.mul_div_cancel _ hp.pos]
  have ep := prime_exponent (by omega : 2 < p) he (by rw [comp];exact large.le) (Nat.mul_pos hm hp.pos)
  have fac : (m*p).primeFactors = insert p m.primeFactors := by
    rw [Nat.primeFactors_mul hm.ne' hp.ne_zero,hp.primeFactors,union_comm,singleton_union]
  rw [exactFormula,fac,prod_insert nm,ep]

noncomputable def lo (m p : ℕ) : ℕ :=
  p^2 * ∏ q ∈ m.primeFactors, q ^ (component m q + (Nat.clog q (p+1)-1))

noncomputable def hi (m p : ℕ) : ℕ :=
  p^2 * ∏ q ∈ m.primeFactors, q ^ (component m q + (Nat.clog q (ordCompl[q] m * (p+1))-1))

theorem sandwich (hm : 0 < m) (hp : p.Prime) (large : 2*m < p)
    (range : ∀ q ∈ m.primeFactors, Linear.Range q p) :
    lo m p ∣ exactFormula (m*p) ∧ exactFormula (m*p) ∣ hi m p := by
  rw [product hm hp large,lo,hi]
  constructor
  · apply mul_dvd_mul_left
    exact prod_dvd_prod_of_dvd _ _ fun q hq =>
      pow_dvd_pow _ (bounds hm hp large hq (range q hq)).1
  apply mul_dvd_mul_left
  exact prod_dvd_prod_of_dvd _ _ fun q hq =>
    pow_dvd_pow _ (bounds hm hp large hq (range q hq)).2

#print axioms bounds
#print axioms sandwich
end Torus.Extension
