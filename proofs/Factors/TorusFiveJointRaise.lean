import TorusFiveJointRead
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}

theorem one_dvd {x y:ℕ} (e:x%q=y%q) : (q:ℤ)^1 ∣ (y:ℤ)-x := by
  rw [mod_nat,pow_one]
  exact e

theorem raise_power {X W:ℤ} (hq:q.Prime) (far:¬(q:ℤ)^d∣W)
    (start:(q:ℤ)^k∣X) (more:(q:ℤ)^(k+d)∣X*W) : (q:ℤ)^(k+1)∣X := by
  obtain ⟨v,e⟩ := start
  rw [e,pow_add,mul_assoc,Int.mul_dvd_mul_iff_left (by have := hq.pos; positivity)] at more
  rw [e,pow_succ]
  apply mul_dvd_mul_left
  by_contra no
  exact far ((Nat.prime_iff_prime_int.mp hq).pow_dvd_of_dvd_mul_left _ no more)

theorem Sheet.go (hq:q.Prime) (H:Sheet q a A B C) (ck:common q k A B)
    (hk:0<k) (lt:k<a) (hc:d≤1) (dz:(q:ℤ)^d∣(C.1:ℤ)-A.1)
    (far:¬(q:ℤ)^(2+d)∣main q a C-main q a A) :
    (q:ℤ)^(k+1)∣(B.1:ℤ)-A.1 := by
  obtain ⟨X,Y,Z,W,ex,ey,ez,ew,e⟩ := H
  simp only [chart] at ex ey ez ew
  have v := (ex.of_dvd (pow_dvd_pow _ lt.le)).dvd_iff.mpr ck.1
  have j := (ez.of_dvd (pow_dvd_pow _ (by omega : d≤a))).dvd_iff.mpr dz
  have ny := (ey.of_dvd (pow_dvd_pow _ (by omega : k+2≤3*a-2))).dvd_iff.mpr
    ((pow_dvd_pow _ (by omega : k+2≤3*k)).trans (ck.big hq.pos a))
  have nw : ¬(q:ℤ)^(2+d)∣W := fun g =>
    far ((ew.of_dvd (pow_dvd_pow _ (by omega : 2+d≤3*a-2))).dvd_iff.mp g)
  apply (ex.of_dvd (pow_dvd_pow _ (show k+1≤a from lt))).dvd_iff.mp
  apply raise_power hq nw v
  rw [e,←add_assoc,pow_add]
  exact mul_dvd_mul ny j

theorem Sheet.raise (hq:q.Prime) (odd:2<q) (H:Sheet q a A B C)
    (x:A.1<q^a) (y:B.1<q^a) (ck:common q k A B) (hk:0<k)
    (different:¬common q 1 A C) :
    (q:ℤ)^(k+1)∣(B.1:ℤ)-A.1 := by
  by_cases lt:k<a
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
    by_cases v:A.1%q=C.1%q
    · apply H.go hq ck hk lt le_rfl (show (q:ℤ)^1 ∣ (C.1:ℤ)-A.1 from one_dvd v)
      intro u
      obtain ⟨f,g⟩ := read_main hq odd (Int.modEq_iff_dvd.mpr u)
      exact different ⟨one_dvd f,one_dvd g⟩
    apply H.go hq ck hk lt (Nat.zero_le _) (by simp)
    exact fun u => v (read_row hq odd (Int.modEq_iff_dvd.mpr u))
  have e := (mod_nat.mp ((pow_dvd_pow _ (le_of_not_gt lt)).trans ck.1)).eq_of_lt_of_lt x y
  rw [e]
  simp

theorem Trace.raise (hq:q.Prime) (odd:2<q) (T:Trace q (b+1) A B C)
    (ck:common q k A B) (hk:0<k) (different:¬common q 1 A C) :
    (q:ℤ)^(k+1)∣(B.2:ℤ)-A.2 := by
  have far : ¬(q:ℤ)^3∣aux q (b+1) C-aux q (b+1) A := by
    intro g
    obtain ⟨f,h⟩ := read_aux hq odd (Int.modEq_iff_dvd.mpr g)
    exact different ⟨one_dvd f,one_dvd h⟩
  apply raise_power hq far ck.2
  rw [show ((B.2:ℤ)-A.2)*(aux q (b+1) C-aux q (b+1) A)=
    (aux q (b+1) B-aux q (b+1) A)*(C.2-A.2) from sub_eq_zero.mp T]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : k+3≤4*k)).trans (ck.small hq.pos _)) _

#print axioms Sheet.raise
#print axioms Trace.raise
end Torus.PairCode
