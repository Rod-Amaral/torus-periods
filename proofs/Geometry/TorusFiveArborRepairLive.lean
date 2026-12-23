import TorusFiveArborRepairBase
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

variable [Fintype κ]

/-- At every remaining collinear triple a far pair supports a genuine
last-digit equation. Only the two counts involving the third group matter. -/
theorem live (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) (Function.uncurry f)) (I:Constant r s f)
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Z:Line r s (f i u) (f j v) (f l w))
    (L:Line (p^a) (p^(a+d)) (f i u) (f j v) (f l w))
    (E:Far p a e (f i u) (f j v) (f l w) W)
    (M:p^k<(copies p a d (f i u) (f i)).card+(copies p a d (f l w) (f l)).card)
    (N:p^k<(copies p a d (f j v) (f j)).card+(copies p a d (f l w) (f l)).card):
    Fixed p a (a+d+1) e (f i u) (f j v):=by
  by_contra D
  have K:Gap p a d (f i u) (f j v):=by
    refine ⟨e,E.1,E.2.1.1,fun Q=>D ?_⟩
    rw [Fixed,show a+d+1+e=a+(e+d+1) by omega,pow_add _ a]
    exact mul_dvd_mul_left _ Q
  have X:Wide p a (f i u) (f j v) (f l w):=
    ⟨e,E.1,E.2.1,(E.2.2.of_dvd (pow_dvd_pow _ E.1.le)).dvd_iff.mpr
      (dvd_mul_of_dvd_right E.2.1.1 _)⟩
  have F:=X.first K L
  have B:Tie p (f i u) (f j v) (f l w) ∨ Tie p (f j v) (f i u) (f l w):=by
    rcases tied p (f i u) (f j v) (f l w) with T|T|T
    · exact .inl T
    · exact .inr ⟨T.2,T.1⟩
    exact .inl ⟨F,T.1.reverse⟩
  rcases B with T|T
  · exact N.not_ge (Rays.bound co H I K ij il jl Z ⟨T,L⟩)
  exact M.not_ge (Rays.bound co H I K.symm ij.symm jl il (swap (rotateLine Z))
    ⟨T,swap (rotateLine L)⟩)

#print axioms live

end Repair

end Torus.Compression
