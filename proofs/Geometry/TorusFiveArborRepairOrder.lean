import TorusFiveArborNineSharp
import TorusFiveArborRayThin
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

/-- The order of the horizontal difference fixes the available vertical precision. -/
def Far (p a e:ℕ) (A B C:Point) (W:ℤ):Prop:=
  e<a ∧ Exact p e (B.1-A.1) ∧ C.1-A.1≡W*(B.1-A.1) [ZMOD (p:ℤ)^a]

def Fixed (p a b e:ℕ) (A B:Point):Prop:=
  (p:ℤ)^(b+e)∣p^a*(B.2-A.2)

theorem Far.required (E:Far p a e A B C W)
    (L:Line (p^a) (p^n) A B C) (bn:b≤n) (D:Fixed p a b e A B):
    C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^b]:=by
  obtain ⟨J,T,F⟩:=E
  obtain ⟨r,t,u,v,P,Q,R,S⟩:=L
  simp only [Int.natCast_pow] at P Q R S
  have K:Exact p e (r*u):=⟨(P.of_dvd (pow_dvd_pow _ J.le)).dvd_iff.mp T.1,
    mt (P.of_dvd (pow_dvd_pow _ J)).dvd_iff.mpr T.2⟩
  have H:(p:ℤ)^a∣(W*r-t)*u:=by
    rw [sub_mul,mul_assoc]
    exact Int.modEq_iff_dvd.mp (R.symm.trans (F.trans (P.mul_left W)))
  have V:(p:ℤ)^(b+e)∣p^a*(r*v):=by
    have Q₁:(p:ℤ)^a*(B.2-A.2)≡p^a*(r*v) [ZMOD (p:ℤ)^a*p^n]:=Q.mul_left'
    rw [←pow_add] at Q₁
    exact (Q₁.of_dvd (pow_dvd_pow _ (show b+e≤a+n by omega))).dvd_iff.mp D
  apply (S.of_dvd (pow_dvd_pow _ bn)).trans
  apply Int.ModEq.trans _ ((Q.symm.of_dvd (pow_dvd_pow _ bn)).mul_left W)
  rw [Int.modEq_iff_dvd,←mul_assoc,←sub_mul]
  apply remove K
  rw [show (W*r-t)*v*(r*u)=(W*r-t)*u*(r*v) by ring]
  obtain ⟨x,I⟩:=H
  rw [I,mul_right_comm]
  exact dvd_mul_of_dvd_left V _

omit [Fact p.Prime] in
theorem Far.sufficient (E:Far p a e A B C W)
    (H:C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^n]):
    Line (p^a) (p^n) A B C:=
  ⟨1,W,B.1-A.1,B.2-A.2,by simp,by simp,by rw [Int.natCast_pow];exact E.2.2,
    by rwa [Int.natCast_pow]⟩

#print axioms Far.required

end Repair

end Torus.Compression
