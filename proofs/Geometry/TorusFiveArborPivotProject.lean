import TorusFiveArborPivotOne
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

/-- Only one point in a triple needs to move. -/
def Turn (p a:ℕ) (g:ι→Point) (c:ι→ℕ) (i j l:ι):Prop:=
  First p (g i) (g j) (g l) ∧ Mobile p a (c l) (g i) (g j) (g l)

def Turns (p a:ℕ) (g:ι→Point) (c:ι→ℕ) (i j l:ι):Prop:=
  Turn p a g c i j l ∨ Turn p a g c j l i ∨ Turn p a g c l i j

omit [Fact p.Prime] in
theorem Turns.cycle (H:Turns p a g c i j l):Turns p a g c j l i:=by
  unfold Turns at *
  tauto

omit [Fact p.Prime] in
theorem Turns.flip (H:Turns p a g c i j l):Turns p a g c i l j:=by
  have K {i j l:ι} (Q:Turn p a g c i j l):Turn p a g c j i l:=by
    obtain ⟨F,L|L|L⟩:=Q
    · exact ⟨F.reverse,.inl L.symm⟩
    · exact ⟨F.reverse,.inr (.inr L)⟩
    exact ⟨F.reverse,.inr (.inl L)⟩
  rcases H with L|L|L
  · exact .inr (.inr (K L))
  · exact .inr (.inl (K L))
  exact .inl (K L)

structure Movable (r s p a m D:ℕ) (f:ι→κ→Point) (c:ι→ℕ) (σ:ι→κ):Prop where
  bound:∀i,c i≤D
  group:∀i,Group p a m (c i) (f i)
  sep:Separated p a D (fun i=>f i (σ i))
  move:∀i j l,i≠j → i≠l → j≠l → Line r s (f i (σ i)) (f j (σ j)) (f l (σ l)) →
    Line (p^a) (p^(a+D)) (f i (σ i)) (f j (σ j)) (f l (σ l)) →
    Turns p a (fun i=>f i (σ i)) c i j l

variable {σ:ι→κ}

theorem Movable.pinned (co:(r*s).Coprime p)
    (H:Cap (r*p^m) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (E:Movable r s p a m D f c σ) (am:a≤m)
    (ij:i≠j) (il:i≠l) (jl:j≠l)
    (Q:Turn p a (fun i=>f i (σ i)) c i j l)
    (Z:Line r s (f i (σ i)) (f j (σ j)) (f l (σ l)))
    (P:Line (p^a) (p^(a+D)) (f i (σ i)) (f j (σ j)) (f l (σ l))):False:=by
  obtain ⟨w,W⟩:=one (E.group l) am (E.bound l) (E.sep _ _ ij) Q.1 Q.2 P n
  exact H (i,σ i) (j,σ j) (l,w) (fun h=>ij (congrArg Prod.fst h))
    (fun h=>il (congrArg Prod.fst h)) (fun h=>jl (congrArg Prod.fst h))
    ((Torus.split ((co.pow_right m).mul_right (co.pow_right n)) _ _ _).mpr
      ⟨I i j l ij il jl _ _ _ Z _ _ _,W⟩)

theorem Movable.project (co:(r*s).Coprime p)
    (H:Cap (r*p^m) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (E:Movable r s p a m D f c σ) (am:a≤m):
    Cap (r*p^a) (s*p^(a+D)) (fun i=>f i (σ i)):=by
  intro i j l ij il jl L
  obtain ⟨Z,P⟩:=(Torus.split ((co.pow_right a).mul_right (co.pow_right (a+D))) _ _ _).mp L
  rcases E.move _ _ _ ij il jl Z P with Q|Q|Q
  · exact E.pinned co H I am ij il jl Q Z P
  · exact E.pinned co H I am jl ij.symm il.symm Q (rotateLine Z) (rotateLine P)
  exact E.pinned co H I am il.symm jl.symm ij Q
    (rotateLine (rotateLine Z)) (rotateLine (rotateLine P))

#print axioms Movable.project

end Pivot

end Torus.Compression
