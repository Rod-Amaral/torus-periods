import TorusFiveArborExampleOrder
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

namespace Examples
variable {δ:ℤ}

variable {Z W:ℤ}

omit [Fact p.Prime] in
theorem agree (A:X≡Y [ZMOD (p:ℤ)^m]) (L:d<m) (Q:Exact p d X):Exact p d Y:=
  ⟨(A.of_dvd (pow_dvd_pow _ L.le)).dvd_iff.mp Q.1,
    mt (A.of_dvd (pow_dvd_pow _ L)).dvd_iff.mpr Q.2⟩

theorem mulOrder (A:Exact p i X) (B:Exact p d W):Exact p (i+d) (X*W):=by
  obtain ⟨x,K,N⟩:=Orders.leading A
  obtain ⟨y,L,M⟩:=Orders.leading B
  rw [K,L,mul_mul_mul_comm,←pow_add]
  apply (Orders.exact_scale (k:=i+d) (J:=0) _).mpr
  refine ⟨by simp,?_⟩
  rw [zero_add,pow_one,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul]
  exact mul_ne_zero N M

theorem forced (A:Exact p i X) (B:Exact p d W) (N:¬(p:ℤ)∣Z) (eq:X*W=Y*Z):
    Exact p (i+d) Y:=by
  have E:=mulOrder A B
  rw [eq,mul_comm] at E
  exact ⟨(Nat.prime_iff_prime_int.mp (prime p)).pow_dvd_of_dvd_mul_left _ N E.1,
    fun Q=>E.2 (dvd_mul_of_dvd_right Q _)⟩

theorem mixed (M:Miss p δ) (hx:x<p^2) (hy:y<p^2) (ne:x≠y)
    (Q:x%p=y%p) (N:x%p≠l%p):
    ¬Flat ((p:ℤ)^2) ((p:ℤ)^6)
      (pair p (graph p δ) x) (pair p (graph p δ) y) (pair p (graph p δ) l):=by
  rintro ⟨X,Y,Z,W,hX,hY,hZ,hW,eq⟩
  obtain ⟨d,D,K⟩:=outside M N
  have A:Exact p 1 ((y:ℤ)-x):=by
    constructor
    · rw [pow_one,←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
      exact Q
    exact fun T=>ne ((mod_nat.mp T).eq_of_lt_of_lt hx hy)
  have B:¬(p:ℤ) ∣ Z:=by
    intro T
    have V:=(hZ.of_dvd (dvd_pow_self _ (by decide:2≠0))).dvd_iff.mp T
    change (p:ℤ) ∣ (l:ℤ)-x at V
    rw [←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at V
    exact N V
  have R:=forced (agree hX.symm (by decide:1<2) A) (agree hW.symm (by omega:d<6) K) B eq
  have:=inside_order Q (agree hY (by omega:1+d<6) R)
  omega

#print axioms mixed

end Examples

end Divide

end Chain

end Torus
