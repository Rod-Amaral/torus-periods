import TorusFiveLargeStep
namespace Torus.Extension
variable {q a p r s b k i : ℕ}

theorem amplify (hq : q.Prime) (ha : 0 < a) (hp : p.Prime) (hr : 0 < r)
    (qr : (r*p).Coprime q) (pr : r.Coprime p)
    (large : 2*(r*q^a) < p)
    (count : r*(p+1) ≤ q^(k+1)) (full : tau (q^a) (q^b) = 2*q^a) :
    Amplifies (r*p) q a (b+k) := by
  intro s hd
  have ps := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos _)
  have cq := divisor_coprime hq qr hd
  let t := ordCompl[p] s
  have ht : 0 < t := Nat.ordCompl_pos p ps.ne'
  have ct := cq.of_dvd_left (Nat.mul_dvd_mul_left (r*p) (Nat.ordCompl_dvd s p))
  have cp := pr.mul_left (Nat.coprime_ordCompl hp ps.ne').symm
  have eq : t * p^(s.factorization p) = s := Nat.div_mul_cancel (Nat.ordProj_dvd s p)
  have x := at_height hq ha hp hr ht ct cp large count full (s.factorization p)
  rwa [eq] at x

theorem upper (hq : q.Prime) (ha : 0 < a) (hp : p.Prime) (hr : 0 < r)
    (qr : (r*p).Coprime q) (pr : r.Coprime p)
    (large : 2*(r*q^a) < p) :
    (exactFormula (r*q^a*p)).factorization q ≤
      (exactFormula (q^a)).factorization q + (Nat.clog q (r*(p+1))-1) := by
  have pos := Nat.mul_pos hr hp.pos
  have hm := (Nat.one_lt_pow ha.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_left _ pos)
  rw [mul_right_comm r (q^a)]
  obtain ⟨le,small⟩ := formula_period _ hm
  apply (amplification_iff hq pos ha qr hm le.1 small).mp
  apply amplify hq ha hp hr qr pr large _ ((power_full_iff hq ha).mpr le_rfl)
  exact (Nat.le_pow_clog hq.one_lt _).trans (Nat.pow_le_pow_right hq.pos (by omega))

theorem lower (hq : q.Prime) (ha : 0 < a) (hp : p.Prime) (hr : 0 < r)
    (qr : (r*p).Coprime q) (pr : r.Coprime p) (range : Linear.Range q p)
    (large : 2*(r*q^a) < p) :
    (exactFormula (q^a)).factorization q + (Nat.clog q (p+1)-1) ≤
      (exactFormula (r*q^a*p)).factorization q := by
  have lo : 2*q^a < p := (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hr)).trans_lt large
  have qa := Nat.one_lt_pow ha.ne' hq.one_lt
  have hm := qa.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have co := ((qr.of_dvd_left (dvd_mul_right r p)).pow_right a).mul_right pr
  have dv := coprime_period_dvd hm hr co.symm
  have sz := hm.trans_le (Nat.le_mul_of_pos_right _ hr)
  have h := (Nat.factorization_le_iff_dvd (formula_period _ hm).1.1.1.ne'
    (formula_period _ sz).1.1.1.ne').mpr dv q
  have ef := (formula_period _ qa).1.1.1.ne'
  have np := pow_ne_zero (Nat.clog q (p+1)-1) hq.ne_zero
  have nq := pow_ne_zero 2 hp.ne_zero
  rw [Linear.formula hq ha hp range lo,Nat.factorization_mul (mul_ne_zero ef np) nq,
    Nat.factorization_mul ef np,add_apply,add_apply,Nat.factorization_pow_self hq,
    mul_comm (q^a*p) r,← mul_assoc] at h
  exact (Nat.le_add_right _ _).trans h

#print axioms upper
#print axioms lower
end Torus.Extension
