import TorusFiveArborNineExample
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SquareNine
variable {F:ℕ→ℤ} {x y o t:ℕ} {u₀ v₀ w₀:Fin 9}

theorem projected [Fintype ι] (E:Cap 9 9 g):
    (univ.image (fun i=>(g i).1%9)).card≤7:=by
  let f:ι→Fin 9:=fun i=>⟨((g i).1%9).toNat,by omega⟩
  have P (i:ι):(g i).1%9=(↑(f i).val:ℤ):=by simp only [f];omega
  have B:(univ.image f).card≤7:=by
    apply occupied (r:=1) (s:=1) (by decide) E 0 0
    intro t T
    obtain ⟨i,_,rfl⟩:=mem_image.mp T
    refine ⟨i,?_,by simp [Int.modEq_iff_dvd]⟩
    simp only [Nat.cast_ofNat,Nat.cast_one,one_mul,zero_add,←P]
    exact (Int.mod_modEq _ _).symm
  have M:univ.image (fun i=>(g i).1%9)=
      (univ.image f).image (fun t=>(t.val:ℤ)):=by
    rw [image_image]
    exact image_congr fun i _=>P i
  rw [M]
  exact card_image_le.trans B

theorem sharp :
    IsGreatest {t:ℕ|∃f:Fin t→Point,Cap 9 9 f ∧ Function.Injective (fun i=>(f i).1%9)} 7:=by
  refine ⟨⟨seven,lower⟩,?_⟩
  rintro t ⟨f,H,I⟩
  have B:=projected H
  rwa [card_image_of_injective _ I,card_univ,Fintype.card_fin] at B

#print axioms projected
#print axioms sharp

end SquareNine

end Torus.Compression
