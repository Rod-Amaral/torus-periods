import TorusFiveArborChainAdd
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

open Torus.Pencil.Arbor.Depth
variable {t u:ℕ}

theorem Short.inside (S:Short p (a+k) (b+d) z)
    (hu:u<p^k)
    (G:∀x<p^a,∀y<p^a,z (u+p^k*y)-z (u+p^k*x)=(p:ℤ)^(b+k)*(w y-w x)):
    Short p a d w:=by
  intro x hx y hy i hi E V
  have lt (x:ℕ) (X:x<p^a):u+p^k*x<p^(a+k):=by
    rw [add_comm a,pow_add,add_comm]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hu _) (by
      rw [←Nat.mul_succ]
      exact Nat.mul_le_mul_left _ X)
  have T:Exact p (k+i) ((↑(u+p^k*y):ℤ)-↑(u+p^k*x)):=by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_sub_add_left_eq_sub,←mul_sub]
    unfold Exact
    rw [Nat.add_assoc,pow_add _ k,pow_add _ k]
    have K:=pow_ne_zero k (Int.natCast_ne_zero.mpr (prime p).ne_zero)
    rw [mul_dvd_mul_iff_left K,mul_dvd_mul_iff_left K]
    exact E
  apply S _ (lt _ hx) _ (lt _ hy) (k+i) (by omega) T
  rw [G _ hx _ hy,show k+i+(b+d)=b+k+(i+d) by omega,pow_add _ (b+k)]
  exact mul_dvd_mul_left _ V

theorem smaller (odd:2<p) (H:Feasible p (a+k+2) (a+k+2+(t+1+d)+1) z)
    (S:Short p (a+k+2) (t+1+d+1) z)
    (P:Prefix p (a+k+2) t z) (v:¬Prefix p (a+k+2) (t+1) z)
    (kt:k≤t) (det:DecidedBy p (a+k+2) (k+1) (t+1) z):
    Block p (a+1) (a+1+d+1):=by
  obtain ⟨u,hu,l,w,E,B,G⟩:=earlyZoom odd H P v kt det
  have :l=a+1+d+1:=by omega
  subst l
  refine ⟨d,rfl,w,B,?_⟩
  rw [show a+k+2=a+1+(k+1) by omega,Nat.add_assoc (t+1)] at S
  exact S.inside hu G

#print axioms Short.inside
#print axioms smaller

end Chain

end Torus
