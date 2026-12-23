import TorusFiveArborRayPeriod
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SquareNine
variable {F:ℕ→ℤ} {x y o t:ℕ} {u₀ v₀ w₀:Fin 9}

def skew (i j k:ℕ) (u v w:Fin 9):Prop:=
  ¬((w.val:ℤ)-u.val)*((j:ℤ)-i)≡((v.val:ℤ)-u.val)*((k:ℤ)-i) [ZMOD 9]

def vertical (v w:Fin 9):Prop:=
  ¬(w.val:ℤ)≡2*v.val [ZMOD 9] ∧
    ((3:ℤ)∣v.val ∨ ¬(w.val:ℤ)≡2*v.val [ZMOD 3])

def test8:Prop:=
  ∀y3:Fin 9,
  skew 0 1 3 0 0 y3 →
  ∀y6:Fin 9,
  skew 0 1 6 0 0 y6 →
  vertical y3 y6 →
  skew 1 3 6 0 y3 y6 →
  ∀y2:Fin 9,
  skew 0 1 2 0 0 y2 →
  skew 0 2 3 0 y2 y3 →
  skew 0 2 6 0 y2 y6 →
  skew 1 2 3 0 y2 y3 →
  skew 1 2 6 0 y2 y6 →
  skew 2 3 6 y2 y3 y6 →
  ∀y4:Fin 9,
  skew 0 1 4 0 0 y4 →
  skew 0 2 4 0 y2 y4 →
  skew 0 4 3 0 y4 y3 →
  skew 0 4 6 0 y4 y6 →
  skew 1 2 4 0 y2 y4 →
  skew 1 3 4 0 y3 y4 →
  skew 1 6 4 0 y6 y4 →
  skew 2 3 4 y2 y3 y4 →
  skew 2 4 6 y2 y4 y6 →
  skew 3 4 6 y3 y4 y6 →
  ∀y7:Fin 9,
  skew 0 1 7 0 0 y7 →
  skew 0 2 7 0 y2 y7 →
  skew 0 7 3 0 y7 y3 →
  skew 0 4 7 0 y4 y7 →
  skew 0 7 6 0 y7 y6 →
  skew 1 2 7 0 y2 y7 →
  skew 1 3 7 0 y3 y7 →
  skew 1 6 7 0 y6 y7 →
  skew 2 3 7 y2 y3 y7 →
  skew 2 4 7 y2 y4 y7 →
  skew 2 6 7 y2 y6 y7 →
  skew 3 4 7 y3 y4 y7 →
  skew 3 7 6 y3 y7 y6 →
  skew 4 6 7 y4 y6 y7 →
  ∀y5:Fin 9,
  skew 0 1 5 0 0 y5 →
  skew 0 2 5 0 y2 y5 →
  skew 0 5 3 0 y5 y3 →
  skew 0 4 5 0 y4 y5 →
  skew 0 5 6 0 y5 y6 →
  skew 0 5 7 0 y5 y7 →
  skew 1 2 5 0 y2 y5 →
  skew 1 3 5 0 y3 y5 →
  skew 1 5 4 0 y5 y4 →
  skew 1 5 6 0 y5 y6 →
  skew 1 5 7 0 y5 y7 →
  skew 2 3 5 y2 y3 y5 →
  skew 2 4 5 y2 y4 y5 →
  skew 2 6 5 y2 y6 y5 →
  skew 2 7 5 y2 y7 y5 →
  skew 3 4 5 y3 y4 y5 →
  skew 3 5 6 y3 y5 y6 →
  skew 3 5 7 y3 y5 y7 →
  skew 4 5 6 y4 y5 y6 →
  skew 4 5 7 y4 y5 y7 →
  skew 5 6 7 y5 y6 y7 →
  False

set_option maxHeartbeats 6200000 in
set_option synthInstance.maxSize 20000 in
set_option maxRecDepth 8192 in
theorem impossible :test8:=by
  unfold test8 skew vertical
  decide +kernel

#print axioms impossible

end SquareNine

end Torus.Compression
