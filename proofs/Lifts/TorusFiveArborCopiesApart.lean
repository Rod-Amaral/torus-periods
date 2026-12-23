import TorusFiveArborCopiesBuild
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
namespace Build
variable {F:Fin 3×Fin p→Point}

theorem turn {A B C:Point} (H:Line m n A B C):Line m n B C A:=by
  obtain ⟨i,j,u,v,a,b,c,e⟩:=H
  exact ⟨j-i,-i,u,v,by simpa [sub_mul] using c.sub a,by simpa [sub_mul] using e.sub b,
    by simpa using a.neg,by simpa using b.neg⟩

omit [Fact p.Prime] in
theorem incompatible {x y z:Id p} (M:p<2^b) (U:x≠y) (V:x≠z) (W:y≠z)
    (H:Line 2 (2^b) (aux x) (aux y) (aux z)):
    slot x≠slot y ∧ slot x≠slot z ∧ slot y≠slot z ∧
    ¬(tag x≠tag y ∧ tag x≠tag z ∧ tag y≠tag z):=by
  have P:=clash M H
  have Q:=clash M (turn H)
  have R:=clash M (turn (turn H))
  simp only [slot,Ne,Prod.ext_iff,Fin.ext_iff,row,tag] at U V W P Q R ⊢
  have X:=x.2.1.isLt
  have Y:=y.2.1.isLt
  have Z:=z.2.1.isLt
  split_ifs at P Q R ⊢ <;> grind

omit [Fact p.Prime] in
theorem separate (M:p<2^b) (C:Valid p (p^2) 3 F)
    {x y z:Id p} (U:x≠y) (V:x≠z) (W:y≠z)
    (H:Line 2 (2^b) (aux x) (aux y) (aux z))
    (L:Line p (p^2) (F (slot x)) (F (slot y)) (F (slot z))):False:=by
  obtain ⟨I,J,K,N⟩:=incompatible M U V W H
  exact N (C _ _ _ I J K L)

#print axioms separate

end Build

end Torus.Projection.Box.Copies.Secant
