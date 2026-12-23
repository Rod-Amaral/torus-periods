import TorusFiveArborNineSub
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SquareNine
variable {F:ℕ→ℤ} {x y o t:ℕ} {u₀ v₀ w₀:Fin 9}

theorem translate (X:ℤ) (r c i:ℕ):
    X+r*((sequence9 c i).val:ℤ)≡X+r*(↑(c+1:ℕ):ℤ)+r*i [ZMOD (r*9:ℕ)]:=by
  rw [Int.natCast_mul,Nat.cast_ofNat,add_assoc,←mul_add,←Int.natCast_add]
  have L:((sequence9 c i).val:ℤ)≡(↑(c+1+i:ℕ):ℤ) [ZMOD 9]:=by
    exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  apply Int.ModEq.add_left
  exact L.mul_left'

theorem occupied (hr:0<r) (E:Cap (r*9) (s*9) g) (X Y:ℤ) (S:Finset (Fin 9))
    (M:∀t∈S,∃i:ι,(g i).1≡X+r*t.val [ZMOD (r*9:ℕ)] ∧ (g i).2≡Y [ZMOD s]):
    S.card≤7:=by
  by_contra! L
  obtain ⟨c,C⟩:=start S L
  obtain ⟨i₀,_⟩:=M _ (C 0 (by decide))
  have K (x:ℕ):∃i:ι,∃b:ℤ,x<8 →
      (g i).1≡X+r*(↑(c+1:ℕ):ℤ)+r*x [ZMOD (r*9:ℕ)] ∧
      (g i).2≡Y+s*b [ZMOD (s*9:ℕ)]:=by
    by_cases U:x<8
    · obtain ⟨i,P,Q⟩:=M _ (C x U)
      obtain ⟨b,B⟩:=Int.modEq_iff_dvd.mp Q.symm
      exact ⟨i,b,fun _=>⟨P.trans (translate _ _ _ _),by rw [←B,add_sub_cancel]⟩⟩
    exact ⟨i₀,0,fun V=>False.elim (U V)⟩
  choose f F P using K
  refine affine E f ?_ (fun _ I=>(P _ I).1) (fun _ I=>(P _ I).2)
  intro i I j J ij V
  have B:=(P i I).1
  rw [V] at B
  have D:=B.symm.trans (P j J).1
  rw [Int.modEq_iff_dvd,add_sub_add_left_eq_sub,←mul_sub,Int.natCast_mul,
    Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hr.ne'),←Int.modEq_iff_dvd,
    Int.natCast_modEq_iff] at D
  exact ij (D.eq_of_lt_of_lt (by omega) (by omega))

#print axioms occupied

end SquareNine

end Torus.Compression
