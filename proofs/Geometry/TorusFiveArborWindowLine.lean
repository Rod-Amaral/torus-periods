import TorusPencilDirection
import TorusCRT
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

def Apart (p:ℕ) (u v w:ℤ):Prop:=¬(v≡u [ZMOD p] ∧ w≡u [ZMOD p])

theorem determinant (le:a≤b) (D:Apart p A.2 B.2 C.2):
    Line (p^a) (p^b) A B C ↔
      (B.1-A.1)*(C.2-A.2) ≡ (B.2-A.2)*(C.1-A.1) [ZMOD (p^a:ℕ)]:=by
  constructor
  · rintro ⟨i,j,u,v,hx,hy,kx,ky⟩
    have d:=Int.ofNat_dvd.mpr (pow_dvd_pow p le)
    exact (hx.mul (ky.of_dvd d)).trans (by
      rw [show i*u*(j*v)=i*v*(j*u) by ring]
      exact ((hy.of_dvd d).mul kx).symm)
  intro Q
  have inv {v:ℤ} (L:¬v≡A.2 [ZMOD p]):
      ∃u:ℤ,(v-A.2)*u ≡ 1 [ZMOD (p^a:ℕ)]:=by
    rw [Nat.cast_pow]
    exact Pencil.inverse (fun E=>L (Int.modEq_iff_dvd.mpr E).symm) a
  unfold Apart at D
  by_cases L:B.2≡A.2 [ZMOD p]
  · obtain ⟨u,U⟩:=inv (show ¬C.2≡A.2 [ZMOD p] from fun T=>D ⟨L,T⟩)
    refine ⟨B.2-A.2,C.2-A.2,(C.1-A.1)*u,1,?_,by simp,?_,by simp⟩
    · convert (U.symm.mul_left (B.1-A.1)).trans ?_ using 1
      · ring
      simpa only [mul_assoc] using Q.mul_right u
    convert U.symm.mul_left (C.1-A.1) using 1 <;>ring
  obtain ⟨u,U⟩:=inv L
  refine ⟨B.2-A.2,C.2-A.2,(B.1-A.1)*u,1,?_,by simp,?_,by simp⟩
  · convert U.symm.mul_left (B.1-A.1) using 1 <;>ring
  calc
    _ ≡ (C.1-A.1)*((B.2-A.2)*u) [ZMOD (p^a:ℕ)]:=by simpa using U.symm.mul_left (C.1-A.1)
    _ ≡ _ [ZMOD (p^a:ℕ)]:=by convert Q.symm.mul_right u using 1 <;>ring

theorem window (D:Apart p A.2 B.2 C.2):
    Line (p^a) (p^b) A B C ↔ Line (p^a) (p^(min a b)) A B C:=by
  rcases le_total b a with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h,determinant h D,determinant le_rfl D]

#print axioms determinant
#print axioms window

end Torus.Branch
