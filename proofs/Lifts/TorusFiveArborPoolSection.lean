import TorusFiveArborPoolEmbed
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SectionLine
variable {F:ι→Point} {x y u v:ℤ}

def place (a b:ℕ) (t x y:ℤ) (A:Point):Point:=(x+a*A.1+t*A.2,y+b*A.2)

def Inside (a b:ℕ) (t x y:ℤ) (A:Point):Prop:=
  ∃q:ℤ,A.2-y=b*q ∧ (a:ℤ)∣A.1-x-t*q

theorem image (A:Point):Inside a b u x y A ↔ ∃B,place a b u x y B=A:=by
  constructor
  · rintro ⟨q,T,r,W⟩
    exact ⟨(r,q),Prod.ext (by simp only [place];linear_combination -W)
      (by simp only [place];linear_combination -T)⟩
  rintro ⟨B,rfl⟩
  exact ⟨B.2,by simp [place],B.1,by simp [place];ring⟩

theorem on_line (P:0<a) (Q:0<b) (D:((a*m:ℕ):ℤ)∣u*n):
    Line (a*m) (b*n) (place a b u x y A) (place a b u x y B) (place a b u x y C) ↔
      Line m n A B C:=by
  have K (R S:Point):
      (place a b u x y R).1-(place a b u x y S).1=(embed a b u R).1-(embed a b u S).1 ∧
      (place a b u x y R).2-(place a b u x y S).2=(embed a b u R).2-(embed a b u S).2:=by
    simp [place,embed,scale,skew]
    ring
  rw [←line P Q D,Line,Line,(K B A).1,(K B A).2,(K C A).1,(K C A).2]

theorem cap (P:0<a) (Q:0<b) (D:((a*m:ℕ):ℤ)∣u*n):
    Cap (a*m) (b*n) (fun i=>place a b u x y (F i)) ↔ Cap m n F:=by
  unfold Cap
  simp only [on_line P Q D]

def Section (a b m n:ℕ) (t x y:ℤ) (s:ℕ):Prop:=
  ∃F:Fin s→Point,Cap (a*m) (b*n) F ∧ ∀i,Inside a b t x y (F i)

theorem section_iff (P:0<a) (Q:0<b) (D:((a*m:ℕ):ℤ)∣u*n):
    Section a b m n u x y s ↔ HasCap m n s:=by
  constructor
  · rintro ⟨F,V,T⟩
    choose g G using fun i=>(image _).mp (T i)
    exact ⟨g,(cap (x:=x) (y:=y) P Q D).mp (by simpa only [G] using V)⟩
  rintro ⟨F,V⟩
  exact ⟨_,(cap P Q D).mpr V,fun _=>(image _).mpr ⟨_,rfl⟩⟩

theorem maximum (P:0<a) (Q:0<b) (D:((a*m:ℕ):ℤ)∣u*n) (M:0<m) (N:0<n):
    IsGreatest {s:ℕ | Section a b m n u x y s} (tau m n):=
  ⟨(section_iff P Q D).mpr (tau_spec M N),
   fun _ T=>Torus.le_tau M ((section_iff P Q D).mp T)⟩

#print axioms section_iff
#print axioms maximum

end SectionLine

end Torus.Compression
