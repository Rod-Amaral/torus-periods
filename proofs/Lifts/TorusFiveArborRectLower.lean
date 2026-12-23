import TorusFiveArborRectAnchor
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

variable {R:Root p (p*m)} {F:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

def grow (R:Root p (p*m)) (c:ℕ) (u:Play m):Play (p*m):=by
  refine ⟨fun y=>c+p*u.val (y/p),?_⟩
  intro d D x y Q
  rcases R.test _ D with E|E
  · rw [E];simp [Int.modEq_iff_dvd]
  obtain ⟨e,rfl⟩:=E
  have K:=(split_test (m:=e) R.pos x y).mp Q
  have B:=u.property _ (Nat.dvd_of_mul_dvd_mul_left R.pos D) _ _ K.2
  rw [Int.natCast_mul]
  exact (B.mul_left').add_left _

def shrink (R:Root p (p*m)) (i:ℕ) (X:Play (p*m)):Play m:=by
  refine ⟨fun y=>X.val (i+p*y)/p,?_⟩
  intro d D x y Q
  have E:(i:ℤ)+p*x≡i+p*y [ZMOD ↑(p*d:ℕ)]:=by
    rw [Int.natCast_mul]
    exact (Q.mul_left').add_left _
  exact ((split_test R.pos _ _).mp (X.property _ (Nat.mul_dvd_mul_left _ D) _ _ E)).2

theorem read_first (R:Root p (p*m)) (X:Play (p*m)) (i:ℕ) (y:ℤ):
    digit p (X.val (i+p*y))=digit p (X.val i):=by
  apply (digit_eq R.pos _ _).mpr
  apply X.property p R.divides
  simp [Int.modEq_iff_dvd]

theorem grow_hit (R:Root p (p*m)) (u:Play m) (A:Point) (L:l<p):
    hit (grow R l u) A=if digit p A.1=l then hit u (A.1/p,A.2/p) else 0:=by
  simp only [hit,grow,split_test R.pos,digit_plus L,offset L]
  split_ifs <;>first|rfl|tauto

theorem push_hit (R:Root p (p*m)) (X:Play (p*m)) (A:Point) (i:ℕ) (L:l<p):
    hit X (l+p*A.1,i+p*A.2)=
      if digit p (X.val i)=l then hit (shrink R i X) A else 0:=by
  simp only [hit,shrink,split_test R.pos,digit_plus L,offset L,read_first R]
  split_ifs <;>first|rfl|grind

theorem reset (R:Root p (p*m)) (X Y:Play (p*m)) (i:ℕ):
    patch R X (grow R (digit p (Y.val i)) (shrink R i Y)) i=patch R X Y i:=by
  apply Subtype.ext
  funext y
  simp only [patch,grow,shrink]
  split
  next Q=>
    have H:=break_digit R.pos y
    rw [Q] at H
    rw [←H]
    have T:=read_first R Y i (y/p)
    rw [←H] at T
    rw [←T,←break_digit R.pos]
  rfl

theorem grow_fixed (R:Root p (p*m)) (l x:ℕ):
    grow R l (fixed m x)=fixed (p*m) (↑(l+p*x:ℕ)):=by
  apply Subtype.ext;funext;simp [grow,fixed]

end Rect

end Torus.Projection.Energy.Fill
