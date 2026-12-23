import TorusFiveArborWindowPeriod
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

namespace Two
local notation "B₂" => ZMod 2
variable {c f g:ι→ZMod 2} {W:Finset ι}

def Proper (E:ι→ι→ι→Prop) (V:Finset ι) (c:ι→B₂):Prop:=
  ∀i∈V,∀j∈V,∀l∈V,E i j l → ¬(c j=c i ∧ c l=c i)

def together (c:ι→B₂) (i j l:ι):Prop:=c j=c i ∧ c l=c i

theorem bit_test (x y z u v w:B₂) (N:¬(v=u ∧ w=u)):
    (y-x)*(w-u)=(v-u)*(z-x) ↔
      (y=x ∧ z=x) ∨ (y+v=x+u ∧ z+w=x+u):=by
  revert x y z u v w
  decide +kernel

theorem fields (D:Apart 2 (Y i) (Y j) (Y l)):
    Line (2^1) (2^(b+1)) (X i,Y i) (X j,Y j) (X l,Y l) ↔
      together (digit 2 X) i j l ∨ together (digit 2 X+digit 2 Y) i j l:=by
  rw [determinant (by omega:1≤b+1) D,pow_one,←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_mul,Int.cast_sub]
  exact bit_test _ _ _ _ _ _ (apart_iff.mp D)

theorem side (H:Safe 2 1 b X Y E V):Proper E V (digit 2 X):=by
  rintro i hi j hj l hl L ⟨J,K⟩
  apply H _ hi _ hj _ hl L
  rw [pow_one]
  refine ⟨Y j-Y i,Y l-Y i,0,1,?_,by simp,?_,by simp⟩
  · rw [mul_zero,Int.modEq_zero_iff_dvd,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    exact J.symm
  rw [mul_zero,Int.modEq_zero_iff_dvd,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  exact K.symm

theorem other (H:Safe 2 1 (b+1) X Y E V):Proper E V (digit 2 X+digit 2 Y):=by
  rintro i hi j hj l hl L ⟨J,K⟩
  by_cases D:Apart 2 (Y i) (Y j) (Y l)
  · exact H _ hi _ hj _ hl L ((fields D).mpr (.inr ⟨J,K⟩))
  rw [apart_iff,not_not] at D
  simp only [Pi.add_apply,D.1,D.2,add_left_inj] at J K
  exact side H _ hi _ hj _ hl L ⟨J,K⟩

theorem crossed (A:Proper E V (digit 2 X)) (B:Proper E V (digit 2 X+digit 2 Y)):
    Cross 2 1 (b+1) X Y E V:=by
  intro i hi j hj l hl L D T
  have P:Line (2^1) (2^(b+1)) (X i,Y i) (X j,Y j) (X l,Y l):=(window D).mpr T
  exact ((fields D).mp P).elim (A _ hi _ hj _ hl L) (B _ hi _ hj _ hl L)

#print axioms fields
#print axioms other
#print axioms crossed

end Two

end Torus.Branch
