import TorusFiveArborViewCube
import TorusFiveArborPerfectDigits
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

namespace Digit
open Torus.Decomposition
variable {F G B₀ B₁ X₀ Y₀:ℕ→ZMod p} {q:ZMod p} {P₀:Finset ℕ}

def first (p a:ℕ) (x:ℕ):ZMod p:=look p a x
def last (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):ZMod p:=look p (a+d) (z x)

theorem delta (M:Y=X+(p:ℤ)^a*R) (N:(p:ℤ)^a≠0):
    look p a Y=look p a X+(R:ZMod p):=by
  rw [look,look,M,Int.add_mul_ediv_left _ _ N,Int.cast_add]

theorem bridge (A:(p:ℤ)^a∣Y-X) (B:(p:ℤ)^(a+d)∣V-U):
    (V-U≡(p:ℤ)^d*S*(Y-X) [ZMOD (p:ℤ)^(a+1+d)]) ↔
      look p (a+d) V-look p (a+d) U=(S:ZMod p)*(look p a Y-look p a X):=by
  obtain ⟨i,I⟩:=A
  obtain ⟨j,J⟩:=B
  have P:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (prime p).ne_zero
  have C:=delta (X:=X) (Y:=Y) (p:=p) (a:=a) (R:=i) (by linear_combination I) (pow_ne_zero _ P)
  have D:=delta (X:=U) (Y:=V) (p:=p) (a:=a+d) (R:=j) (by linear_combination J) (pow_ne_zero _ P)
  rw [C,D,add_sub_cancel_left,add_sub_cancel_left,←Int.cast_mul,ZMod.intCast_eq_intCast_iff,
    I,J,Int.modEq_iff_dvd,Int.modEq_iff_dvd,show a+1+d=a+d+1 by omega,pow_succ,
    show (p:ℤ)^d*S*(p^a*i)=p^(a+d)*(S*i) by rw [pow_add];ring,←mul_sub,
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ P)]

theorem meet (E:Bundle p a d z x y):
    Meet p d (a+1+d) z S x y ↔
      last p a d z y-last p a d z x=(S:ZMod p)*(first p a y-first p a x):=
  bridge E.1 (Int.modEq_iff_dvd.mp E.2)

theorem top (M:U≡V [ZMOD (p:ℤ)^(a+d)]):
    (U≡V [ZMOD (p:ℤ)^(a+1+d)]) ↔ look p (a+d) U=look p (a+d) V:=by
  rw [Torus.Decomposition.higher (Int.modEq_iff_dvd.mp M),Int.modEq_iff_dvd,show a+1+d=a+d+1 by omega]

theorem first_ne (X:x<p^(a+1)) (Y:y<p^(a+1)) (I:x≠y) (B:Same p a x y):
    first p a x≠first p a y:=by
  exact mt (Torus.Decomposition.higher B).mp (exact_at X Y I B).2

def write (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (F:ℕ→ZMod p) (x:ℕ):ℤ:=
  z x+(p:ℤ)^(a+d)*((F x-last p a d z x).val:ℤ)

theorem kept (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (F:ℕ→ZMod p):Low p a d z (write p a d z F):=by
  intro i _
  rw [Int.modEq_iff_dvd,write,←neg_sub,add_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem saved (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (F:ℕ→ZMod p):
    last p a d (write p a d z F)=F:=by
  funext x
  have N: (p:ℤ)^(a+d)≠0:=pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  rw [last,write,delta (R:=((F x-last p a d z x).val:ℤ)) (X:=z x) rfl N,Int.cast_natCast,
    ZMod.natCast_zmod_val,last,add_sub_cancel]

end Digit

end View

end Switch

end Torus.Compression.Repair.Prune
