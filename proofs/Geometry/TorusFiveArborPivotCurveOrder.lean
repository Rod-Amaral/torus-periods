import TorusFiveArborPivotCurve
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

namespace Twins
open Examples Torus.Compression.Pivot.Rows

omit [Fact p.Prime] in
theorem collision (T:(p:ℤ)∣curve p y-curve p x):Examples.sq p x=Examples.sq p y:=
  sq_iff.mp (((base p y).sub (base p x)).dvd_iff.mp T)

omit [Fact p.Prime] in
theorem tie (B:Examples.sq p x=Examples.sq p y):
    (p:ℤ)^2∣curve p y-curve p x:=
  Int.modEq_iff_dvd.mp ((low p x).trans (by rw [B];exact (low p y).symm))

theorem secondDigit (T:(p:ℤ)^3∣curve p y-curve p x):
    Examples.sq p (x/p)=Examples.sq p (y/p):=by
  have B:=collision ((dvd_pow_self _ (by decide:3≠0)).trans T)
  unfold curve at T
  rw [B,add_sub_add_left_eq_sub,←mul_sub,pow_succ,
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at T
  apply sq_iff.mp
  rw [add_sub_add_comm] at T
  exact (dvd_add_left (dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _))).mp T

theorem limit (N:x%p≠y%p):¬(p:ℤ)^4∣curve p y-curve p x:=by
  intro T
  have B:=collision ((dvd_pow_self _ (by decide:4≠0)).trans T)
  have C:=secondDigit ((pow_dvd_pow _ (by decide:3≤4)).trans T)
  unfold curve at T
  rw [B,C,add_sub_add_left_eq_sub,←mul_sub,add_sub_add_left_eq_sub,←mul_sub,←mul_assoc,
    ←pow_succ,pow_succ _ 3,Int.mul_dvd_mul_iff_left
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    ←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at T
  exact N (T.eq_of_lt_of_lt (Nat.mod_lt _ (prime p).pos) (Nat.mod_lt _ (prime p).pos))

theorem orders (N:x%p≠y%p):∃d,d<4 ∧ d≠1 ∧ Exact p d (curve p y-curve p x):=by
  obtain ⟨d,D,K⟩:=order_below (limit N)
  refine ⟨d,D,?_,K⟩
  rintro rfl
  exact K.2 (tie (collision (by simpa only [pow_one] using K.1)))

omit [Fact p.Prime] in
theorem inside_order (B:x%p=y%p) (E:Exact p d (curve p y-curve p x)):d=2:=by
  rw [inner B] at E
  have U:sq p (x/p)≠sq p (y/p):=by
    intro N
    exact E.2 (by rw [N,sub_self,mul_zero];exact dvd_zero _)
  have R:Exact p (2) ((p:ℤ)^(2)*(sq p (y/p)-sq p (x/p))):=by
    constructor
    · exact dvd_mul_right _ _
    intro T
    rw [pow_succ] at T
    have H:0<p:=by
      by_contra! h
      exact U (by simp [show p=0 by omega])
    exact U (sq_iff.mp (Int.dvd_of_mul_dvd_mul_left
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr H.ne')) T))
  exact exact_unique E R


#print axioms orders
#print axioms inside_order

end Twins

end Divide

end Chain

end Torus
