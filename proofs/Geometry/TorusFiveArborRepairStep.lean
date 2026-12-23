import TorusFiveArborRepairOrder
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

theorem Far.persist (E:Far p a e A B C W)
    (L:Line (p^a) (p^b) A B C) (D:¬Fixed p a (b+1) e A B) (n:ℕ):
    Line (p^a) (p^n) A B C:=by
  have K:=E.1
  obtain ⟨q,_,U⟩:=order_below (show ¬(p:ℤ)^b∣B.2-A.2 from fun H=>D
    ((pow_dvd_pow _ (show b+1+e≤a+b by omega)).trans (by rw [pow_add];exact mul_dvd_mul_left _ H)))
  have V:a+q≤b+e:=by
    by_contra! R
    apply D
    apply dvd_trans (pow_dvd_pow _ (show b+1+e≤a+q by omega))
    rw [pow_add]
    exact mul_dvd_mul_left _ U.1
  let d:=a+q-e
  have T:d+e=a+q:=by dsimp [d];omega
  have B₁:Fixed p a d e A B:=by
    rw [Fixed,T,pow_add]
    exact mul_dvd_mul_left _ U.1
  have R:=E.required L (show d≤b by omega) B₁
  obtain ⟨Z,H⟩:=ratio U ((R.of_dvd (pow_dvd_pow _ (show q≤d by omega))).dvd_iff.mpr
    (dvd_mul_of_dvd_right U.1 W)) (b+n)
  have G:=Int.modEq_iff_dvd.mp (R.symm.trans (H.of_dvd
    (pow_dvd_pow _ (show d≤b+n by omega))))
  rw [←sub_mul] at G
  refine ⟨1,Z,B.1-A.1,B.2-A.2,by simp,by simp,?_,?_⟩
  · rw [Int.natCast_pow]
    apply E.2.2.trans
    rw [Int.modEq_iff_dvd,←sub_mul]
    apply remove U
    rw [mul_right_comm,←T,pow_add]
    exact mul_dvd_mul G E.2.1.1
  rw [Int.natCast_pow]
  exact H.of_dvd (pow_dvd_pow _ (Nat.le_add_left _ _))

theorem Far.step (E:Far p a e A B C W) (L:Line (p^a) (p^b) A B C):
    Line (p^a) (p^(b+1)) A B C ↔
      (Fixed p a (b+1) e A B →
        C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^(b+1)]):=by
  refine ⟨fun M D=>E.required M le_rfl D,fun F=>?_⟩
  by_cases D:Fixed p a (b+1) e A B
  · exact E.sufficient (F D)
  exact E.persist L D _

#print axioms Far.persist
#print axioms Far.step

end Repair

end Torus.Compression
