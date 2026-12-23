import TorusFiveArborWindowPeriod
namespace Torus.Branch
open Finset
open scoped Classical
variable {p a b k h r m n:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι:Type} {X Y Z:ι→ℤ} {V:Finset ι} {E:ι→ι→ι→Prop} {i j l:ι}

namespace Colors
local notation "F" => ZMod p
variable {c f g:ι→ZMod p} {W:Finset ι}

def Proper (E:ι→ι→ι→Prop) (V:Finset ι) (c:ι→F):Prop:=
  ∀i∈V,∀j∈V,∀l∈V,E i j l → ¬(c j=c i ∧ c l=c i)

def Family (E:ι→ι→ι→Prop) (V:Finset ι) (c f:ι→F):Prop:=
  ∀t:F,Proper E V (fun i=>c i+t*f i)

theorem criterion (x y z u v w:F) (N:¬(v=u ∧ w=u)):
    (y-x)*(w-u)=(v-u)*(z-x) ↔
      ∃t:F, y+t*v=x+t*u ∧ z+t*w=x+t*u:=by
  constructor
  · intro H
    by_cases D:v=u
    · have h:=sub_ne_zero.mpr (show w≠u from fun h=>N ⟨D,h⟩)
      rw [D,sub_self,zero_mul] at H
      have K:=(mul_eq_zero.mp H).resolve_right h
      refine ⟨(x-z)/(w-u),by rw [D,sub_eq_zero.mp K],?_⟩
      linear_combination div_mul_cancel₀ (x-z) h
    have H₁:=sub_ne_zero.mpr D
    let t:=(x-y)/(v-u)
    have T:t*(v-u)=x-y:=div_mul_cancel₀ _ H₁
    refine ⟨t,by linear_combination T,?_⟩
    apply mul_right_cancel₀ H₁
    linear_combination (w-u)*T - H
  rintro ⟨t,J,K⟩
  linear_combination (w-u)*J - (v-u)*K

theorem fields (D:Apart p (Y i) (Y j) (Y l)):
    Line (p^1) (p^(b+1)) (X i,Y i) (X j,Y j) (X l,Y l) ↔
      ∃t:F, digit p X j+t*digit p Y j=digit p X i+t*digit p Y i ∧
        digit p X l+t*digit p Y l=digit p X i+t*digit p Y i:=by
  rw [determinant (by omega:1≤b+1) D,pow_one,←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_mul,Int.cast_sub]
  exact criterion _ _ _ _ _ _ (apart_iff.mp D)

omit [Fact p.Prime] in
theorem side (H:Safe p 1 b X Y E V):Proper E V (digit p X):=by
  rintro i hi j hj l hl L ⟨J,K⟩
  apply H _ hi _ hj _ hl L
  rw [pow_one]
  refine ⟨Y j-Y i,Y l-Y i,0,1,?_,by simp,?_,by simp⟩
  · rw [mul_zero,Int.modEq_zero_iff_dvd,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    exact J.symm
  rw [mul_zero,Int.modEq_zero_iff_dvd,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  exact K.symm


theorem family (H:Safe p 1 (b+1) X Y E V):Family E V (digit p X) (digit p Y):=by
  rintro t i hi j hj l hl L ⟨J,K⟩
  by_cases D:Apart p (Y i) (Y j) (Y l)
  · exact H _ hi _ hj _ hl L ((fields D).mpr ⟨t,J,K⟩)
  rw [apart_iff,not_not] at D
  simp only [D.1,D.2,add_left_inj] at J K
  exact side H _ hi _ hj _ hl L ⟨J,K⟩

theorem crossed (A:Family E V (digit p X) (digit p Y)):
    Cross p 1 (b+1) X Y E V:=by
  intro i hi j hj l hl L D T
  have P:Line (p^1) (p^(b+1)) (X i,Y i) (X j,Y j) (X l,Y l):=(window D).mpr T
  obtain ⟨t,R⟩:=(fields D).mp P
  exact A t _ hi _ hj _ hl L R

#print axioms fields
#print axioms family
#print axioms crossed

end Colors

end Torus.Branch
