import TorusFiveArborNineBound
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SquareNine
variable {F:ℕ→ℤ} {x y o t:ℕ} {u₀ v₀ w₀:Fin 9}

def fiber (z:ℕ→ℤ) (a b x:ℕ) (Y:ℤ):Finset (Fin 9):=
  univ.filter (fun t=>z (x+3^a*t.val)≡Y [ZMOD (3:ℤ)^b])

theorem nine (H:Feasible 3 (a+2) (b+3) z) (I:x<3^a) (Y:ℤ):
    (fiber z a b x Y).card≤7:=by
  let g:=fun i:Fin (3^(a+2))=>Tree.pt 3 z i.val
  have E:Cap (3^(a+2)) (3^(b+3)) g:=by
    intro i j k ij ik jk
    exact H.free _ i.isLt _ j.isLt _ k.isLt (fun Z=>ij (Fin.ext Z))
      (fun Z=>ik (Fin.ext Z)) (fun Z=>jk (Fin.ext Z))
  have C:Cap (3^a*9) (3^(b+1)*9) g:=by
    rw [show (9:ℕ)=3^2 by decide,←pow_add,←pow_add]
    exact E
  apply occupied (by positivity) C (x:ℤ) (3*Y)
  intro t T
  have B:x+3^a*t.val<3^(a+2):=by
    rw [pow_add]
    have K:=Nat.mul_le_mul_left (3^a) (show t.val+1≤3^2 from t.isLt)
    rw [Nat.mul_succ] at K
    omega
  refine ⟨⟨_,B⟩,?_,?_⟩
  · simp [g,Tree.pt]
  have V:z (x+3^a*t.val)≡Y [ZMOD (3:ℤ)^b]:=(mem_filter.mp T).2
  rw [Int.natCast_pow,Nat.cast_ofNat,pow_succ']
  exact V.mul_left'

theorem nine729 (H:Feasible 3 6 14 z) (I:x<81) (Y:ℤ):
    (fiber z 4 11 x Y).card≤7:=nine (a:=4) (b:=11) H I Y

#print axioms nine
#print axioms nine729

end SquareNine

end Torus.Compression
