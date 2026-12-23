import TorusFiveArborNineTable
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SquareNine
variable {F:ℕ→ℤ} {x y o t:ℕ} {u₀ v₀ w₀:Fin 9}

def Free8 (F:ℕ→ℤ):Prop:=
  ∀i:ℕ,i<8 → ∀j:ℕ,j<8 → ∀k:ℕ,k<8 → i≠j → i≠k → j≠k →
    ¬Line 9 9 ((i:ℤ),F i) ((j:ℤ),F j) ((k:ℤ),F k)

theorem unit (Q:¬(3:ℤ)∣X) (V:T*X≡Y*R [ZMOD 9]):
    ∃t:ℤ,R≡t*X [ZMOD 9] ∧ T≡t*Y [ZMOD 9]:=by
  obtain ⟨u,U⟩:=Pencil.inverse (p:=3) Q 2
  norm_num at U
  refine ⟨R*u,?_,?_⟩
  · convert (U.symm.mul_left R) using 1 <;>ring
  apply Int.ModEq.trans _ (show T*X*u≡R*u*Y [ZMOD 9] by
    convert V.mul_right u using 1;ring)
  convert (U.symm.mul_left T) using 1 <;>ring

theorem Free8.test (E:Free8 F) (i j k:ℕ) (H:i<8 ∧ j<8 ∧ k<8 ∧ i≠j ∧ i≠k ∧ j≠k ∧
    ¬(3:ℤ)∣(j:ℤ)-i) (I:F i=(u₀.val:ℤ)) (J:F j=(v₀.val:ℤ)) (K:F k=(w₀.val:ℤ)):
    skew i j k u₀ v₀ w₀:=by
  obtain ⟨X,Y,Z,A,B,C,N⟩:=H
  intro Q
  obtain ⟨t,P,T⟩:=unit N Q
  apply E _ X _ Y _ Z A B C
  rw [I,J,K]
  exact ⟨1,t,(j:ℤ)-i,(v₀.val:ℤ)-u₀.val,by simp,by simp,by simpa using P,by simpa using T⟩

theorem Free8.special (E:Free8 F) (I:F 0=0) (J:F 3=(v₀.val:ℤ)) (K:F 6=(w₀.val:ℤ)):
    vertical v₀ w₀:=by
  have P:=E 0 (by decide) 3 (by decide) 6 (by decide) (by decide) (by decide) (by decide)
  rw [I,J,K] at P
  norm_num at P
  constructor
  · intro H
    exact P ⟨1,2,3,v₀.val,by norm_num,by simp,by norm_num,by simpa using H⟩
  apply or_iff_not_imp_left.mpr
  intro N H
  obtain ⟨u,U⟩:=Pencil.inverse (p:=3) N 2
  norm_num at U
  have B:(6:ℤ)≡w₀.val*u*3 [ZMOD 9]:=by
    have V:=(H.mul_right u).trans (show (2:ℤ)*v₀.val*u≡2 [ZMOD 3] by
      convert (U.of_dvd (by decide:(3:ℤ)∣9)).mul_left 2 using 1 <;>ring)
    have D:(3:ℤ)*2≡3*(w₀.val*u) [ZMOD 3*3]:=V.symm.mul_left'
    convert D using 1 <;>ring
  have R:(w₀.val:ℤ)≡w₀.val*u*v₀.val [ZMOD 9]:=by
    convert U.symm.mul_left (w₀.val:ℤ) using 1 <;>ring
  exact P ⟨1,w₀.val*u,3,v₀.val,by norm_num,by simp,by simpa using B,by simpa using R⟩

#print axioms Free8.special

end SquareNine

end Torus.Compression
