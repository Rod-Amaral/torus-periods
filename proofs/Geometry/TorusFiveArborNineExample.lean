import TorusFiveArborNineFiber
import TorusFiveArborPivotDet
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SquareNine
variable {F:ℕ→ℤ} {x y o t:ℕ} {u₀ v₀ w₀:Fin 9}

open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Rows.Sample

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192


def seven (i:Fin 7):Point:=
  (i.val,match i.val with
    | 0=>0
    | 1=>0
    | 2=>1
    | 3=>1
    | 4=>4
    | 5=>8
    | _=>4)

def full (i:Fin 9):Point:=
  match i.val with
  | 0=>(0,0)
  | 1=>(1,0)
  | 2=>(0,1)
  | 3=>(1,1)
  | 4=>(3,2)
  | 5=>(4,2)
  | 6=>(2,3)
  | 7=>(2,4)
  | _=>(8,5)

def Good (f:ι→Point):Prop:=
  ∀i j k:ι,i≠j → i≠k → j≠k →
    Sample.test 9 9 ((f j).1-(f i).1) ((f j).2-(f i).2)
      ((f k).1-(f i).1) ((f k).2-(f i).2)

theorem check {f:ι→Point} (H:Good f):Cap 9 9 f:=
  fun _ _ _ ij ik jk L=>excludes (H _ _ _ ij ik jk) (determinant L)

theorem lower :Cap 9 9 seven ∧ Function.Injective (fun i=>(seven i).1%9):=by
  constructor
  · apply check
    unfold Good Sample.test
    decide +kernel
  intro i j E
  change (i.val:ℤ)%9=(j.val:ℤ)%9 at E
  exact Fin.ext (by omega)

theorem exampleNine :Cap 9 9 full:=by
  apply check
  unfold Good Sample.test
  decide +kernel

#print axioms lower
#print axioms exampleNine

end SquareNine

end Torus.Compression
