import TorusFiveNeedleImplode
import TorusFivePairedGap
namespace Torus.TwoRows
open Finset
open scoped Classical
variable {p b d h : ℕ} [Fact p.Prime] {I : Type} {f : I → Point} {A B C : Point}
local notation "F" => ZMod p

def cut (d:ℕ) (u:Point) : Point := (u.1,u.2/(d:ℤ))
def digit (p d:ℕ) (u:Point) : ZMod p := ((u.2/(d:ℤ)):ℤ)

omit [Fact p.Prime] in
theorem divide_y (h:B.2≡A.2 [ZMOD d]) :
    B.2-A.2=(d:ℤ)*((cut d B).2-(cut d A).2) := by
  change B.2%d=A.2%d at h
  unfold cut
  dsimp
  linear_combination h - Int.emod_add_mul_ediv B.2 d + Int.emod_add_mul_ediv A.2 d

omit [Fact p.Prime] in
theorem cast_y (pd:0<d) (lo:B.2≡A.2 [ZMOD d]) :
    digit p d B=digit p d A ↔ B.2≡A.2 [ZMOD (d*p:ℕ)] := by
  rw [digit,digit,ZMod.intCast_eq_intCast_iff,Nat.cast_mul]
  have hi := divide_y lo
  change B.2-A.2=(d:ℤ)*(B.2/(d:ℤ)-A.2/(d:ℤ)) at hi
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  rw [←neg_sub, ←neg_sub B.2 A.2,hi,dvd_neg,dvd_neg]
  exact (mul_dvd_mul_iff_left (by positivity : (d:ℤ)≠0)).symm

omit [Fact p.Prime] in
theorem strip (pd:0<d) (lo:B.2≡A.2 [ZMOD d]) (lo':C.2≡A.2 [ZMOD d]) :
    Line p (d*b) A B C ↔ Line p b (cut d A) (cut d B) (cut d C) := by
  constructor
  · rintro ⟨i,j,u,v,x,y,z,w⟩
    apply Digits.Flat.line
    apply Digits.shrink one_ne_zero (show (d:ℤ)≠0 by positivity) _ (A':=cut d A)
      (B':=cut d B) (C':=cut d C) (A:=A) (B:=B) (C:=C)
      (by simp [cut]) (divide_y lo) (by simp [cut]) (divide_y lo')
    rw [one_mul,←Nat.cast_mul]
    exact ⟨i*u,i*v,j*u,j*v,x.symm,y.symm,z.symm,w.symm,by ring⟩
  rintro ⟨i,j,u,v,x,y,z,w⟩
  refine ⟨i,j,u,d*v,x,?_,z,?_⟩
  · rw [divide_y lo,mul_left_comm i,Nat.cast_mul];exact y.mul_left'
  · rw [divide_y lo',mul_left_comm j,Nat.cast_mul];exact w.mul_left'

omit [Fact p.Prime] in
theorem flat_row (lo:B.2≡A.2 [ZMOD b]) (lo':C.2≡A.2 [ZMOD b]) : Line p b A B C := by
  refine ⟨B.1-A.1,C.1-A.1,1,0,by simp,?_,by simp,?_⟩
  · simpa using lo.sub (Int.ModEq.refl A.2)
  simpa using lo'.sub (Int.ModEq.refl A.2)

#print axioms strip
end Torus.TwoRows
