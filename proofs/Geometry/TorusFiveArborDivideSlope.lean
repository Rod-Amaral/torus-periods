import TorusFiveArborOrderClasses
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

/-- Every input pair from the same class at depth a gains D extra digits. -/
def Deep (p a m D:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^m,∀y<p^m,∀i,a≤ i → (p:ℤ)^i∣(y:ℤ)-x → (p:ℤ)^(i+D)∣z y-z x

/-- A line with this property admits vertical corrections while preserving
    the current horizontal precision. -/
def Adjustable (p a D:ℕ) (U V:ℤ):Prop:=
  ∀i,a≤ i → ∀Y:ℤ,(p:ℤ)^(i+D)∣Y → ∀n:ℕ,∃r:ℤ,(p:ℤ)^i∣r*U ∧ r*V≡Y [ZMOD (p:ℤ)^n]

theorem adjust (J:j<a) (C:(p:ℤ)^j∣R*U) (B:¬(p:ℤ)^(j+D+1)∣R*V):
    Adjustable p a D U V:=by
  obtain ⟨l,L,E⟩:=order_below B
  obtain ⟨w,W,N⟩:=Orders.leading E
  obtain ⟨c,G⟩:=C
  intro i I Y A n
  obtain ⟨u,T⟩:=Pencil.inverse (p:=p) (t:=w)
    (fun K=>N ((ZMod.intCast_zmod_eq_zero_iff_dvd w p).mpr K)) n
  obtain ⟨b,rfl⟩:=A
  obtain ⟨k,K⟩:=Nat.exists_eq_add_of_le (by omega:l≤ i+D)
  refine ⟨(p:ℤ)^k*b*u*R,?_,?_⟩
  · rw [mul_assoc _ R U,G]
    apply dvd_trans (pow_dvd_pow _ (show i≤k+j by omega))
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  rw [mul_assoc _ R V,W,K,pow_add]
  convert T.mul_left ((p:ℤ)^l*p^k*b) using 1 <;>ring

theorem onSlope (S:Short p a D z) (hx:x<p^a) (hy:y<p^a) (ne:x≠y)
    (A:(y:ℤ)-x≡R*U [ZMOD (p:ℤ)^a])
    (B:(p:ℤ)*z y-p*z x≡R*V [ZMOD (p:ℤ)^(a+D)]):
    Adjustable p a D U V:=by
  obtain ⟨j,J,E⟩:=order_below (show ¬(p:ℤ)^a∣(y:ℤ)-x from fun E=>
    ne ((mod_nat.mp E).eq_of_lt_of_lt hx hy))
  apply adjust (R:=R) J ((A.of_dvd (pow_dvd_pow _ J.le)).dvd_iff.mp E.1)
  intro Q
  have C:=(B.of_dvd (pow_dvd_pow _ (show j+D+1≤a+D by omega))).dvd_iff.mpr Q
  rw [←mul_sub,pow_succ',Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)] at C
  exact S x hx y hy j J E C

#print axioms adjust
#print axioms onSlope

end Divide

end Chain

end Torus
