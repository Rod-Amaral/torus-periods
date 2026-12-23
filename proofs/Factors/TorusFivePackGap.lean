import TorusFivePackRead
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}

def OrderAt (d:ℕ) (u:ℤ) := (2:ℤ)^d∣u ∧ ¬(2:ℤ)^(d+1)∣u

theorem transfer_gap {X Y Z W:ℤ} (eq:X*W=Y*Z) (fw:OrderAt d W)
    (hy:(2:ℤ)^(d+g)∣Y) (hz:(2:ℤ)^k∣Z) : (2:ℤ)^(k+g)∣X := by
  obtain ⟨⟨u,eu⟩,nu⟩ := fw
  have ne : ¬(2:ℤ)∣u := by
    intro w
    apply nu
    rw [eu,pow_succ]
    exact mul_dvd_mul_left _ w
  have dv := mul_dvd_mul hy hz
  rw [←eq,eu,mul_left_comm,←pow_add,show d+g+k=d+(k+g) by omega,pow_add,
    Int.mul_dvd_mul_iff_left (by positivity)] at dv
  rw [mul_comm X u] at dv
  exact (Nat.prime_iff_prime_int.mp Nat.prime_two).pow_dvd_of_dvd_mul_left _ ne dv

theorem double_gap (hx:x<2^a) (hy:y<2^a) (hz:z<2^a)
    (hr:r<2^t) (hs:s<2^t) (hw:w<2^t) (pos:0<g)
    (low:OrderAt d (weave a t z w-weave a t x r))
    (high:OrderAt (d+g) (weave a t y s-weave a t x r))
    (extra:(2:ℤ)^(d/2+g)∣(s:ℤ)-r)
    (B:Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (mark a t e x r) (mark a t e y s)
      (mark a t e z w)) : False := by
  have dj : (2:ℤ)^((d+g+1)/2)∣(s:ℤ)-r :=
    (pow_dvd_pow _ (by omega : (d+g+1)/2≤d/2+g)).trans extra
  have no : ¬(2:ℤ)^((d+g+1+1)/2)∣(y:ℤ)-x :=
    fun v => high.2 (weave_deep a t (d:=d+g+1) v dj)
  have same := (unpack_bits hx hy hr hs high.1).1
  have strict : (d+g+1)/2 < (d+g+1+1)/2 := by
    by_contra! h
    exact no ((pow_dvd_pow _ h).trans same)
  have short : (d+g+1+1)/2 ≤ a := by
    by_contra! h
    have eq := (mod_nat.mp ((pow_dvd_pow _ (by omega : a≤(d+g+1)/2)).trans same)).eq_of_lt_of_lt hx hy
    exact no (by rw [eq];simp)
  have fx := (unpack_bits hx hz hr hw low.1).1
  obtain ⟨X,Y,Z,W,ex,ey,ez,ew,eq⟩ := B
  simp only [mark,add_sub_add_left_eq_sub,←mul_sub] at ex ey ez ew
  have sy : (2:ℤ)^(d+1+g)∣Y := by
    apply (ey.of_dvd (pow_dvd_pow _ (by omega : d+1+g≤2*a-1))).dvd_iff.mpr
    rw [show d+1+g=d+g+1 by omega,pow_succ']
    exact mul_dvd_mul_left _ high.1
  have sw : OrderAt (d+1) W := by
    constructor
    · apply (ew.of_dvd (pow_dvd_pow _ (by omega : d+1≤2*a-1))).dvd_iff.mpr
      rw [pow_succ']
      exact mul_dvd_mul_left _ low.1
    intro dv
    have u := (ew.of_dvd (pow_dvd_pow _ (by omega : d+1+1≤2*a-1))).dvd_iff.mp dv
    rw [pow_succ' _ (d+1),Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)] at u
    exact low.2 u
  have sz := (ez.of_dvd (pow_dvd_pow _ (by omega : (d+1)/2≤a))).dvd_iff.mpr fx
  have sx := transfer_gap eq sw sy sz
  exact no ((ex.of_dvd (pow_dvd_pow _ short)).dvd_iff.mp
    ((pow_dvd_pow _ (by omega : (d+g+1+1)/2≤(d+1)/2+g)).trans sx))

#print axioms double_gap
end Torus.Interleave
