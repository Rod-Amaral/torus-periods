import TorusFiveArborPivotDet
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

namespace Interleave
open Torus.Digits Torus.Compression.Pivot
variable {X Y Z U V:ℤ} {c h r u v w:ℕ} {P Q R:Point}

theorem strike (H:Line (p^a) (p^b) P Q R) (J:j<a) (L:l≤a)
    (K:k≤b) (M:m≤b) (N:m+j≤k+l)
    (A:Exact p j (Q.1-P.1)) (B:(p:ℤ)^k∣Q.2-P.2) (C:(p:ℤ)^l∣R.1-P.1):
    (p:ℤ)^m∣R.2-P.2:=by
  obtain ⟨r,s,x,y,E,F,G,I⟩:=H
  simp only [Int.natCast_pow] at E F G I
  have T:Exact p j (r*x):=⟨(E.of_dvd (pow_dvd_pow _ J.le)).dvd_iff.mp A.1,
    mt (E.of_dvd (pow_dvd_pow _ J)).dvd_iff.mpr A.2⟩
  apply (I.of_dvd (pow_dvd_pow _ M)).dvd_iff.mpr
  apply Torus.Compression.Pivot.remove T
  apply (pow_dvd_pow _ N).trans
  rw [pow_add,show s*y*(r*x)=r*y*(s*x) by ring]
  exact mul_dvd_mul ((F.of_dvd (pow_dvd_pow _ K)).dvd_iff.mp B)
    ((G.of_dvd (pow_dvd_pow _ L)).dvd_iff.mp C)

omit [Fact p.Prime] in
theorem preserve (E:Exact p j X) (A:(p:ℤ)^(j+1)∣Y):Exact p j (X+Y):=by
  exact ⟨dvd_add E.1 ((pow_dvd_pow _ (Nat.le_succ j)).trans A),fun D=>E.2 ((dvd_add_left A).mp D)⟩

theorem scale (E:Exact p j X) (h:ℕ):Exact p (h+j) ((p:ℤ)^h*X):=by
  rw [Exact,add_assoc,pow_add,pow_add,
    Int.mul_dvd_mul_iff_left (pow_ne_zero h (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    Int.mul_dvd_mul_iff_left (pow_ne_zero h (Int.natCast_ne_zero.mpr (prime p).ne_zero))]
  exact E

omit [Fact p.Prime] in
theorem apart (hx:x<p) (hy:y<p) (N:x≠y):Exact p 0 ((y:ℤ)-x):=by
  refine ⟨by simp,?_⟩
  rw [zero_add,pow_one,←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
  exact fun E=>N (E.eq_of_lt_of_lt hx hy)

omit [Fact p.Prime] in
theorem order (L:¬(p:ℤ)^a∣X):∃j<a,Exact p j X:=by
  induction a with
  | zero=>simp at L
  | succ a ih=>
    by_cases D:(p:ℤ)^a∣X
    · exact ⟨a,by omega,D,L⟩
    obtain ⟨j,J,V⟩:=ih D
    exact ⟨j,by omega,V⟩

end Interleave

end Torus.Chain.Canopy
