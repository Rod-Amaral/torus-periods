import TorusFiveArborNineRule
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SquareNine
variable {F:ℕ→ℤ} {x y o t:ℕ} {u₀ v₀ w₀:Fin 9}

theorem finish (y:ℕ→Fin 9) (E:Free8 F) (A:F 0=0) (B:F 1=0) (M:∀i,F i=(y i).val):False:=by
  have I:F 0=((0:Fin 9).val:ℤ):=A
  have J:F 1=((0:Fin 9).val:ℤ):=B
  exact impossible
    (y 3)
    (E.test 0 1 3 (by decide) I J (M 3))
    (y 6)
    (E.test 0 1 6 (by decide) I J (M 6))
    (E.special A (M 3) (M 6))
    (E.test 1 3 6 (by decide) J (M 3) (M 6))
    (y 2)
    (E.test 0 1 2 (by decide) I J (M 2))
    (E.test 0 2 3 (by decide) I (M 2) (M 3))
    (E.test 0 2 6 (by decide) I (M 2) (M 6))
    (E.test 1 2 3 (by decide) J (M 2) (M 3))
    (E.test 1 2 6 (by decide) J (M 2) (M 6))
    (E.test 2 3 6 (by decide) (M 2) (M 3) (M 6))
    (y 4)
    (E.test 0 1 4 (by decide) I J (M 4))
    (E.test 0 2 4 (by decide) I (M 2) (M 4))
    (E.test 0 4 3 (by decide) I (M 4) (M 3))
    (E.test 0 4 6 (by decide) I (M 4) (M 6))
    (E.test 1 2 4 (by decide) J (M 2) (M 4))
    (E.test 1 3 4 (by decide) J (M 3) (M 4))
    (E.test 1 6 4 (by decide) J (M 6) (M 4))
    (E.test 2 3 4 (by decide) (M 2) (M 3) (M 4))
    (E.test 2 4 6 (by decide) (M 2) (M 4) (M 6))
    (E.test 3 4 6 (by decide) (M 3) (M 4) (M 6))
    (y 7)
    (E.test 0 1 7 (by decide) I J (M 7))
    (E.test 0 2 7 (by decide) I (M 2) (M 7))
    (E.test 0 7 3 (by decide) I (M 7) (M 3))
    (E.test 0 4 7 (by decide) I (M 4) (M 7))
    (E.test 0 7 6 (by decide) I (M 7) (M 6))
    (E.test 1 2 7 (by decide) J (M 2) (M 7))
    (E.test 1 3 7 (by decide) J (M 3) (M 7))
    (E.test 1 6 7 (by decide) J (M 6) (M 7))
    (E.test 2 3 7 (by decide) (M 2) (M 3) (M 7))
    (E.test 2 4 7 (by decide) (M 2) (M 4) (M 7))
    (E.test 2 6 7 (by decide) (M 2) (M 6) (M 7))
    (E.test 3 4 7 (by decide) (M 3) (M 4) (M 7))
    (E.test 3 7 6 (by decide) (M 3) (M 7) (M 6))
    (E.test 4 6 7 (by decide) (M 4) (M 6) (M 7))
    (y 5)
    (E.test 0 1 5 (by decide) I J (M 5))
    (E.test 0 2 5 (by decide) I (M 2) (M 5))
    (E.test 0 5 3 (by decide) I (M 5) (M 3))
    (E.test 0 4 5 (by decide) I (M 4) (M 5))
    (E.test 0 5 6 (by decide) I (M 5) (M 6))
    (E.test 0 5 7 (by decide) I (M 5) (M 7))
    (E.test 1 2 5 (by decide) J (M 2) (M 5))
    (E.test 1 3 5 (by decide) J (M 3) (M 5))
    (E.test 1 5 4 (by decide) J (M 5) (M 4))
    (E.test 1 5 6 (by decide) J (M 5) (M 6))
    (E.test 1 5 7 (by decide) J (M 5) (M 7))
    (E.test 2 3 5 (by decide) (M 2) (M 3) (M 5))
    (E.test 2 4 5 (by decide) (M 2) (M 4) (M 5))
    (E.test 2 6 5 (by decide) (M 2) (M 6) (M 5))
    (E.test 2 7 5 (by decide) (M 2) (M 7) (M 5))
    (E.test 3 4 5 (by decide) (M 3) (M 4) (M 5))
    (E.test 3 5 6 (by decide) (M 3) (M 5) (M 6))
    (E.test 3 5 7 (by decide) (M 3) (M 5) (M 7))
    (E.test 4 5 6 (by decide) (M 4) (M 5) (M 6))
    (E.test 4 5 7 (by decide) (M 4) (M 5) (M 7))
    (E.test 5 6 7 (by decide) (M 5) (M 6) (M 7))

def reduce (F:ℕ→ℤ) (i:ℕ):Fin 9:=
  ⟨((F i-F 0-i*(F 1-F 0))%9).toNat,by omega⟩

theorem restore (F:ℕ→ℤ) (i:ℕ):
    F i≡(reduce F i).val+F 0+i*(F 1-F 0) [ZMOD 9]:=by
  unfold Int.ModEq reduce
  dsimp only
  omega

theorem normalized (E:Free8 F):Free8 (fun i=>(reduce F i).val):=by
  intro i I j J k K ij ik jk L
  obtain ⟨x,y,u,v,P,Q,R,T⟩:=L
  apply E _ I _ J _ K ij ik jk
  refine ⟨x,y,u,v+u*(F 1-F 0),P,?_,R,?_⟩
  · simp only [Nat.cast_ofNat] at P Q ⊢
    apply ((restore F j).sub (restore F i)).trans
    convert Q.add (P.mul_right (F 1-F 0)) using 1 <;>ring
  simp only [Nat.cast_ofNat] at R T ⊢
  apply ((restore F k).sub (restore F i)).trans
  convert T.add (R.mul_right (F 1-F 0)) using 1 <;>ring

theorem noEight (F:ℕ→ℤ):¬Free8 F:=by
  intro E
  exact finish (reduce F) (normalized E) (by simp [reduce]) (by simp [reduce]) (fun _=>rfl)

#print axioms finish
#print axioms noEight

end SquareNine

end Torus.Compression
