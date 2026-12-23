import TorusFiveArborPivotProject
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

def Bad (p a:ℕ) (g:ι→Point) (c:ι→ℕ) (i j:ι):Prop:=
  ¬Gap p a (c i) (g i) (g j) ∧ ¬Gap p a (c j) (g i) (g j)

omit [Fact p.Prime] in
theorem Bad.symm (B:Bad p a g c i j):Bad p a g c j i:=
  ⟨fun K=>B.2 K.symm,fun K=>B.1 K.symm⟩

omit [Fact p.Prime] in
theorem both (N:¬Turns p a g c i j l)
    (F:First p (g i) (g j) (g l)) (G:First p (g j) (g l) (g i)):
    Bad p a g c l i:=by
  constructor
  · intro H
    exact N (.inl ⟨F,.inr (.inl H.symm)⟩)
  intro H
  exact N (.inr (.inl ⟨G,.inr (.inr H)⟩))

omit [Fact p.Prime] in
theorem missed (N:¬Turns p a g c i j l) (F:¬First p (g i) (g j) (g l)):
    Bad p a g c i j:=by
  have K:First p (g j) (g l) (g i):=(first_or p _ _ _).resolve_left
    (fun L=>F L.reverse)
  have T:First p (g l) (g i) (g j):=((first_or p _ _ _).resolve_left F).reverse
  exact both (fun Q=>N Q.cycle.cycle) K T

omit [Fact p.Prime] in
theorem triangle (N:¬Turns p a g c i j l)
    (A:Bad p a g c i j → First p (g i) (g j) (g l))
    (B:Bad p a g c j l → First p (g j) (g l) (g i))
    (C:Bad p a g c l i → First p (g l) (g i) (g j)):
    Bad p a g c i j ∧ Bad p a g c j l ∧ Bad p a g c l i:=by
  have M:¬Turns p a g c j l i:=fun Q=>N Q.cycle.cycle
  have K:¬Turns p a g c l i j:=fun Q=>N Q.cycle
  have F:First p (g i) (g j) (g l):=Classical.byContradiction (fun Z=>Z (A (missed N Z)))
  have G:First p (g j) (g l) (g i):=Classical.byContradiction (fun Z=>Z (B (missed M Z)))
  have H:First p (g l) (g i) (g j):=Classical.byContradiction (fun Z=>Z (C (missed K Z)))
  exact ⟨both M G H,both K H F,both N F G⟩

structure Sparse (p a:ℕ) (g:ι→Point) (c:ι→ℕ):Prop where
  earliest:∀i j l,i≠j → Bad p a g c i j → First p (g i) (g j) (g l)
  triangleFree:∀i j l,i≠j → i≠l → j≠l →
    Bad p a g c i j → Bad p a g c j l → ¬Bad p a g c l i

omit [Fact p.Prime] in
theorem Sparse.turns (B:Sparse p a g c) (ij:i≠j) (il:i≠l) (jl:j≠l):
    Turns p a g c i j l:=by
  by_contra N
  obtain ⟨P,Q,R⟩:=triangle N (B.earliest _ _ _ ij) (B.earliest _ _ _ jl)
    (B.earliest _ _ _ il.symm)
  exact B.triangleFree _ _ _ ij il jl P Q R

#print axioms Sparse.turns

end Pivot

end Torus.Compression
