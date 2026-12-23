import TorusFiveArborMeanThree
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

def offset (p d:ℕ) (z:ℕ→ℤ) (S:ℤ) (x:ℕ):ℤ:=z x-(p:ℤ)^d*S*x

noncomputable def digit (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (S:ℤ) (x:ℕ):ZMod p:=
  look p (a+d) (offset p d z S x)

omit [Fact p.Prime] in
theorem offset_eq:Meet p d b z S x y ↔
    offset p d z S x≡offset p d z S y [ZMOD (p:ℤ)^b]:=by
  simp only [Meet,offset,Int.modEq_iff_dvd]
  rw [←neg_sub,dvd_neg]
  ring_nf

theorem upper (E:e≤a) (A:Same p e x y) (B:Meet p d (a+d) z S x y) (R:ℤ):
    Meet p d (a+1+d) z (S+(p:ℤ)^(a-e)*R) x y ↔
      digit p a d z S y-digit p a d z S x=(R:ZMod p)*(Digit.first p e y-Digit.first p e x):=by
  have K:=Digit.bridge (a:=e) (d:=a-e+d) (S:=R)
    (X:=(x:ℤ)) (Y:=(y:ℤ)) (U:=offset p d z S x) (V:=offset p d z S y) (p:=p) A
    (by rw [show e+(a-e+d)=a+d by omega];exact Int.modEq_iff_dvd.mp (offset_eq.mp B))
  rw [show e+(a-e+d)=a+d by omega,show e+1+(a-e+d)=a+1+d by omega] at K
  rw [digit,digit,Digit.first,Digit.first,←K]
  simp only [Meet,offset,Int.modEq_iff_dvd,pow_add _ (a-e)]
  ring_nf

theorem equal (B:Meet p d (a+d) z S x y):
    Meet p d (a+1+d) z S x y ↔ digit p a d z S x=digit p a d z S y:=by
  rw [offset_eq,digit,digit]
  exact Digit.top (offset_eq.mp B)

omit [Fact p.Prime] in
theorem next (P:Low p a d z w) (X:x<p^(a+1)) (Y:y<p^(a+1))
    (M:Meet p d (a+d) z S x y):Meet p d (a+d) w S x y:=
  ((P _ Y).sub (P _ X)).trans M

theorem first_hold (E:e<a) (A:Same p a x y):Digit.first p e x=Digit.first p e y:=
  (Torus.Decomposition.higher ((pow_dvd_pow _ E.le).trans A)).mpr ((pow_dvd_pow _ E).trans A)

theorem first_split (A:Exact p e ((y:ℤ)-x)):Digit.first p e x≠Digit.first p e y:=
  mt (Torus.Decomposition.higher A.1).mp A.2

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
