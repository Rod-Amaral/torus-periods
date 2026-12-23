import TorusFiveNearJump
namespace Torus.Near
variable {p q r a k j d:ℕ}

theorem threshold (hq:q.Prime) (ha:0<a) (hp:p.Prime) (hr:r.Prime)
    (qr:(r*p).Coprime q) (pr:r.Coprime p)
    (large:2*(r*q^a)<p) (range:Linear.Range r p) (other:Linear.Range q p)
    (few:d<r) (wide:Wide r p d)
    (gap:r^(Nat.clog r (p+1)-1)+d<p+1)
    (price:r*(p+1)≤q^(k+1)+d+1)
    (room:p+q^a≤r^(Nat.clog r (p+1))) (left:r*p<q^(k+1))
    (small:q^k<p+1) :
    (exactFormula (r*q^a*p)).factorization q =
      (exactFormula (q^a)).factorization q+k := by
  have check := tail hr hp range few wide gap price
  have g : 2*r ≤ q^(k+1) := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hp.two_le).trans left.le
  simpa only [pow_one] using Mix.mixed_exact (u:=p) (v:=1) hq ha hp hr (by decide : 0<1)
    (by simpa using qr) (by simpa using pr) (by simpa using large) range other
    (by simpa using g) check rfl (by simpa using room) (by rw [pow_one,mul_comm p r];omega) small

theorem rounded (hq:q.Prime) (ha:0<a) (hp:p.Prime) (hr:r.Prime)
    (rq:r<q) (large:2*(r*q^a)<p) (range:Linear.Range r p) (other:Linear.Range q p)
    (wide:Wide r p (r-2))
    (gap:r^(Nat.clog r (p+1)-1)+(r-2)<p+1)
    (room:p+q^a≤r^(Nat.clog r (p+1))) (lower:r*p<q^(k+1))
    (upper:q^(k+1)<r*(p+1)) :
    (exactFormula (r*q^a*p)).factorization q =
      (exactFormula (q^a)).factorization q+k := by
  have qp := Linear.smaller hq other
  have two := hr.two_le
  have small : q^k<p+1 := by
    rw [pow_succ,mul_comm (q^k)] at upper
    exact Nat.lt_of_mul_lt_mul_left (upper.trans_le (Nat.mul_le_mul_right _ rq.le))
  apply threshold hq ha hp hr
    (((Nat.coprime_primes hr hq).mpr rq.ne).mul_left ((Nat.coprime_primes hp hq).mpr qp.ne'))
    ((Nat.coprime_primes hr hp).mpr (rq.trans qp).ne) large range other (by omega)
    wide gap _ room lower small
  rw [mul_add,mul_one]
  omega

#print axioms threshold
#print axioms rounded
end Torus.Near
