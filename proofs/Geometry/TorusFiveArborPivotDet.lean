import TorusFiveArborPivot729
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Rows
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {c₀:Fin (p^a)→ℕ}

namespace Sample

def DivTest (m n:ℕ) (X Y U V:ℤ):Prop:=
  ∀d:ℤ,d∣(m:ℤ)*n → d∣(n:ℤ)*X → d∣(n:ℤ)*U → d∣(m:ℤ)*Y → d∣(m:ℤ)*V → d∣X*V-U*Y

theorem determinant (H:Line m n A B C):
    DivTest m n (B.1-A.1) (B.2-A.2) (C.1-A.1) (C.2-A.2):=by
  obtain ⟨r,s,x,y,P,Q,R,T⟩:=H
  obtain ⟨a,E⟩:=Int.modEq_iff_dvd.mp P
  obtain ⟨b,F⟩:=Int.modEq_iff_dvd.mp Q
  obtain ⟨c,G⟩:=Int.modEq_iff_dvd.mp R
  obtain ⟨k,J⟩:=Int.modEq_iff_dvd.mp T
  have K:((B.1-A.1)+(m:ℤ)*a)*((C.2-A.2)+(n:ℤ)*k)=
      ((C.1-A.1)+(m:ℤ)*c)*((B.2-A.2)+(n:ℤ)*b):=by
    rw [←E,←J,←G,←F]
    ring
  intro d MN X U Y V
  have W:=dvd_sub (dvd_add (dvd_mul_of_dvd_left U b) (dvd_mul_of_dvd_left Y c))
    (dvd_add (dvd_mul_of_dvd_left X k) (dvd_mul_of_dvd_left V a))
  have Z:=dvd_add W (dvd_mul_of_dvd_left MN (c*b-a*k))
  convert Z using 1
  linear_combination K

def test (m n:ℕ) (X Y U V:ℤ):Prop:=
  let d:ℤ:=Int.gcd ((m:ℤ)*n) (Int.gcd ((n:ℤ)*X) (Int.gcd ((n:ℤ)*U) (Int.gcd ((m:ℤ)*Y) ((m:ℤ)*V))))
  ¬d∣X*V-U*Y

theorem excludes (B:test m n X Y U V):¬DivTest m n X Y U V:=by
  intro H
  apply B
  apply H
  · exact Int.gcd_dvd_left _ _
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
  · exact (Int.gcd_dvd_right _ _).trans ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _))
  · exact (Int.gcd_dvd_right _ _).trans ((Int.gcd_dvd_right _ _).trans
      ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)))
  exact (Int.gcd_dvd_right _ _).trans ((Int.gcd_dvd_right _ _).trans
    ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)))

#print axioms determinant
#print axioms excludes

end Sample

end Rows

end Pivot

end Torus.Compression
