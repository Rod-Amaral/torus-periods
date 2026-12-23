import TorusFiveArborPoolSeats
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SectionLine
variable {F:ι→Point} {x y u v:ℤ}

def scale (a b:ℕ) (A:Point):Point:=(a*A.1,b*A.2)
def skew (t:ℤ) (A:Point):Point:=(A.1+t*A.2,A.2)
def embed (a b:ℕ) (t:ℤ) (A:Point):Point:=scale 1 b (skew t (scale a 1 A))

theorem scale_line (P:0<a) (Q:0<b):
    Line (a*m) (b*n) (scale a b A) (scale a b B) (scale a b C) ↔ Line m n A B C:=by
  constructor
  · intro H
    have V:=exactFlat H
    rw [Nat.cast_mul,Nat.cast_mul] at V
    apply Digits.Flat.line
    apply shrink (Int.natCast_ne_zero.mpr P.ne') (Int.natCast_ne_zero.mpr Q.ne') V <;>
      simp only [scale,mul_sub]
  rintro ⟨i,j,u,v,S,T,U,V⟩
  refine ⟨i,j,a*u,b*v,?_,?_,?_,?_⟩ <;>simp only [scale,Nat.cast_mul,←mul_sub]
  · simpa only [mul_left_comm i] using S.mul_left' (c:=(a:ℤ))
  · simpa only [mul_left_comm i] using T.mul_left' (c:=(b:ℤ))
  · simpa only [mul_left_comm j] using U.mul_left' (c:=(a:ℤ))
  · simpa only [mul_left_comm j] using V.mul_left' (c:=(b:ℤ))

theorem shift (D:(m:ℤ)∣x*n) (H:Line m n A B C):
    Line m n (skew x A) (skew x B) (skew x C):=by
  obtain ⟨i,j,u,v,S,T,U,V⟩:=H
  refine ⟨i,j,u+x*v,v,?_,T,?_,V⟩
  · convert S.add ((T.mul_left' (c:=x)).of_dvd D) using 1 <;> first | ring1 | (simp only [skew];ring)
  convert U.add ((V.mul_left' (c:=x)).of_dvd D) using 1 <;> first | ring1 | (simp only [skew];ring)

theorem skew_line (D:(m:ℤ)∣x*n):
    Line m n (skew x A) (skew x B) (skew x C) ↔ Line m n A B C:=by
  refine ⟨fun T=>?_,shift D⟩
  have E:(m:ℤ)∣-x*n:=by rw [neg_mul];exact dvd_neg.mpr D
  simpa [skew] using shift E T

theorem line (P:0<a) (Q:0<b) (D:((a*m:ℕ):ℤ)∣x*n):
    Line (a*m) (b*n) (embed a b x A) (embed a b x B) (embed a b x C) ↔ Line m n A B C:=by
  have T:=scale_line (m:=a*m) (n:=n) (by decide:0<1) Q
    (A:=skew x (scale a 1 A)) (B:=skew x (scale a 1 B)) (C:=skew x (scale a 1 C))
  rw [one_mul,skew_line D] at T
  have U:=scale_line (m:=m) (n:=n) P (by decide:0<1) (A:=A) (B:=B) (C:=C)
  rw [one_mul] at U
  exact T.trans U

#print axioms line

end SectionLine

end Torus.Compression
