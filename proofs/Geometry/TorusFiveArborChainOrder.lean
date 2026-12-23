import TorusFiveArborChainShort
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

omit [Fact p.Prime] in
theorem firstInput (p a x:ℕ):(x:ℤ) ≡ ↑(x%p^a) [ZMOD (p:ℤ)^a]:=by
  rw [←Int.natCast_pow]
  exact Int.natCast_modEq_iff.mpr (show x ≡ x%p^a [MOD p^a] from (Nat.mod_mod _ _).symm)

theorem deep (d:ℕ) (L:Lip p w) (ai:a≤ i)
    (Q:(p:ℤ)^i∣(y:ℤ)-x):
    (p:ℤ)^(i+d)∣join p a d z w y-join p a d z w x:=by
  have E:x%p^a=y%p^a:=mod_nat.mp ((pow_dvd_pow _ ai).trans Q)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le ai
  rw [pow_add,suffix E] at Q
  have J:=Int.dvd_of_mul_dvd_mul_left
    (pow_ne_zero a (Int.natCast_ne_zero.mpr (prime p).ne_zero)) Q
  rw [strip E,show a+i+d=a+d+i by omega,pow_add _ (a+d)]
  exact mul_dvd_mul_left _ (L J)

theorem compatible (a d:ℕ) (Z:Lip p z) (W:Lip p w):Lip p (join p a d z w):=by
  intro i x y D
  by_cases ai:a≤ i
  · exact (pow_dvd_pow _ (show i≤ i+d by omega)).trans (deep d W ai D)
  have E:(p:ℤ)^i∣(↑(y%p^a):ℤ)-↑(x%p^a):=
    (((firstInput p a y).sub (firstInput p a x)).of_dvd (pow_dvd_pow _ (by omega:i≤a))).dvd_iff.mp D
  exact (((leading (w:=w) (d:=d) (z:=z) (p:=p) (a:=a) y).sub (leading x)).of_dvd
    (pow_dvd_pow _ (by omega:i≤a+d))).dvd_iff.mpr (Z E)

theorem far (H:Short p a d z) (Q:x%p^a≠y%p^a) (w:ℕ→ℤ):
    ∃j<a,(p:ℤ)^j∣(y:ℤ)-x ∧ ¬(p:ℤ)^(j+d)∣join p a d z w y-join p a d z w x:=by
  have J {i:ℕ} (le:i≤a): (p:ℤ)^i∣(y:ℤ)-x ↔ (p:ℤ)^i∣(↑(y%p^a):ℤ)-↑(x%p^a):=
    (((firstInput p a y).sub (firstInput p a x)).of_dvd (pow_dvd_pow _ le)).dvd_iff
  obtain ⟨j,A,B⟩:=order_below (show ¬(p:ℤ)^a∣(y:ℤ)-x from fun E=>Q (mod_nat.mp E))
  have L:=Nat.pow_pos (prime p).pos (n:=a)
  have T:=H _ (Nat.mod_lt x L) _ (Nat.mod_lt y L) j A ⟨(J A.le).mp B.1,mt (J A).mpr B.2⟩
  refine ⟨j,A,B.1,fun E=>T ?_⟩
  exact (((leading (w:=w) (d:=d) (z:=z) (p:=p) (a:=a) y).sub (leading x)).of_dvd
    (pow_dvd_pow _ (by omega:j+d≤a+d))).dvd_iff.mp E

#print axioms far

end Chain

end Torus
