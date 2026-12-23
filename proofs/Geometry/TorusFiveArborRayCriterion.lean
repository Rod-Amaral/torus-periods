import TorusFiveArborRayBound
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

variable [Fintype κ]

def Protected (p a k D:ℕ) [Fact p.Prime] (f:ι→κ→Point) (g:ι→Point) (i j:ι):Prop:=
  Link p a k D f g i j ∨ ∃d≤D,Gap p a d (g i) (g j) ∧
    p^k<(copies p a d (g i) (f i)).card+(copies p a d (g j) (f j)).card

theorem Protected.lift (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I:Constant r s f) (S:Separated p a D (fun i=>f i (σ i)))
    (E:Protected p a k D f (fun i=>f i (σ i)) j l)
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Q:Tie p (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (Z:Line r s (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (P:Line (p^a) (p^(a+D)) (f i (σ i)) (f j (σ j)) (f l (σ l))):False:=by
  rcases E with T|⟨d,V,G,L⟩
  · exact T.lift co H I.invariant S ij il jl Q Z P
  exact L.not_ge (bound co H I (earlier (S _ _ ij) Q.1 P G V) ij il jl Z
    ⟨Q,lowerLine P V⟩)

structure Criterion (p a k D:ℕ) [Fact p.Prime] (f:ι→κ→Point) (g:ι→Point):Prop where
  sep:Separated p a D g
  edges:∀i j l,i≠j → ¬Protected p a k D f g i j → AllowedEdge p a (g i) (g j) (g l)
  triangles:∀i j l,i≠j → i≠l → j≠l →
    Protected p a k D f g i j ∨ Protected p a k D f g j l ∨ Protected p a k D f g l i

theorem Criterion.pin (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I:Constant r s f) (J:Criterion p a k D f (fun i=>f i (σ i)))
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Q:Tie p (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (Z:Line r s (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (P:Line (p^a) (p^(a+D)) (f i (σ i)) (f j (σ j)) (f l (σ l))):False:=by
  by_cases L:Protected p a k D f (fun i=>f i (σ i)) j l
  · exact L.lift co H I J.sep ij il jl Q Z P
  have E:=(J.edges j l i jl L).first (J.sep j l jl) (rotateLine P)
  rcases J.triangles i j l ij il jl with K|K|K
  · exact K.lift co H I J.sep il.symm jl.symm ij ⟨Q.2.reverse,E.reverse⟩
      (rotateLine (rotateLine Z)) (rotateLine (rotateLine P))
  · exact L K
  exact K.lift co H I J.sep jl ij.symm il.symm ⟨E,Q.1.reverse⟩ (rotateLine Z) (rotateLine P)

theorem Criterion.project (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f))
    (I:Constant r s f) (J:Criterion p a k D f (fun i=>f i (σ i))):
    Cap (r*p^a) (s*p^(a+D)) (fun i=>f i (σ i)):=by
  intro i j l ij il jl L
  obtain ⟨Z,P⟩:=(Torus.split ((co.pow_right a).mul_right (co.pow_right (a+D))) _ _ _).mp L
  rcases tied p (f i (σ i)) (f j (σ j)) (f l (σ l)) with Q|Q|Q
  · exact J.pin co H I ij il jl Q Z P
  · exact J.pin co H I jl ij.symm il.symm Q (rotateLine Z) (rotateLine P)
  exact J.pin co H I il.symm jl.symm ij Q
    (rotateLine (rotateLine Z)) (rotateLine (rotateLine P))


theorem ofJoint (H:Joint p a k D f g):Criterion p a k D f g:=by
  refine ⟨H.sep,fun _ _ _ ij K=>H.edges _ _ _ ij (fun L=>K (.inl L)),?_⟩
  intro i j l ij il jl
  rcases H.triangles _ _ _ ij il jl with K|K|K
  · exact .inl (.inl K)
  · exact .inr (.inl (.inl K))
  exact .inr (.inr (.inl K))

#print axioms Criterion.project
#print axioms ofJoint

end Rays

end Majority

end Pivot

end Torus.Compression
