import TorusFiveArborOffsetAvoid
import TorusFiveArborWordExact
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

namespace Forge
open Build
variable {x y z:ℤ×ℕ} {a₁ a₂ a₃:ℕ} {v₁ v₂:ℤ}

def col (p h:ℕ) (x:ℤ×ℕ):ℤ:=if x.1= -1 then 1 else if x.1=0 then 0 else (p:ℤ)^h

def digit (p k d h:ℕ) (u:ℤ) (i:ℕ):ℕ:=
  if u= -1 then code p k (min (h+d) k) i
  else rotated p k d (Sums.top p k d h) (bottom p k d h) (decide (u≠0)) i

def out (p k d h:ℕ) (W:ℤ) (x:ℤ×ℕ):ℤ:=
  if x.1=0 then W*digit p k d h x.1 x.2 else (digit p k d h x.1 x.2:ℤ)

def target (p h:ℕ) (u t c:ℤ):ℤ:=
  if u= -1 then t+c else if u=0 then (1-(p:ℤ)^h)*c else t*(p:ℤ)^h+c

omit [Fact p.Prime] in
theorem hit (W₂:(1-(p:ℤ)^h)*W≡1 [ZMOD (p:ℤ)^k])
    (H:On p k (col p h) (out p k d h W) x t₀ c₀):
    (digit p k d h x.1 x.2:ℤ)≡target p h x.1 t₀ c₀ [ZMOD (p:ℤ)^k]:=by
  by_cases K:x.1=0
  · have V:W*digit p k d h x.1 x.2≡c₀ [ZMOD (p:ℤ)^k]:=by
      simpa [On,out,col,K] using H
    have I:=(V.mul_left (1-(p:ℤ)^h))
    rw [←mul_assoc] at I
    have Q:=(W₂.symm.mul_right (digit p k d h x.1 x.2)).trans I
    simpa [target,K] using Q
  by_cases X:x.1= -1 <;>simpa [On,out,col,target,K,X] using H

theorem separate (D:d<k) (W₂:(1-(p:ℤ)^h)*W≡1 [ZMOD (p:ℤ)^k])
    (X:x.2<p^k) (Y:y.2<p^k)
    (V:On p k (col p h) (out p k d h W) x t₀ c₀)
    (U:On p k (col p h) (out p k d h W) y t₀ c₀)
    (J:x≠y):x.1≠y.1:=by
  intro L
  have K:=hit W₂ V
  rw [L] at K
  have T:=K.trans (hit W₂ U).symm
  apply J
  refine Prod.ext L ?_
  unfold digit at T
  split at T
  · exact code_inj (min_le_right _ _) X Y T
  exact rotated_inj D.le (pow_pos (Fact.out:p.Prime).pos _)
    (pow_pos (Fact.out:p.Prime).pos _) (Sums.product p k d h) X Y T

#print axioms separate

end Forge

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
