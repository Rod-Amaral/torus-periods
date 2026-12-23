import TorusFiveArborPivotWide
import TorusFiveArborGroupPeriod
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

def Across (p a:ℕ) (g:ι→Point) (c:ι→ℕ):Prop:=
  ∀i j,i≠j → Bad p a g c i j → ¬(p:ℤ)∣(g j).1-(g i).1

def NoTriangle (p a:ℕ) (g:ι→Point) (c:ι→ℕ):Prop:=
  ∀i j l,i≠j → i≠l → j≠l → Bad p a g c i j → Bad p a g c j l → ¬Bad p a g c l i

structure Network (p a m D:ℕ) (f:ι→κ→Point) (c:ι→ℕ) (σ:ι→κ):Prop where
  bound:∀i,c i≤D
  group:∀i,Group p a m (c i) (f i)
  sep:Separated p a D (fun i=>f i (σ i))
  edges:∀i j l,i≠j → Bad p a (fun i=>f i (σ i)) c i j →
    AllowedEdge p a (f i (σ i)) (f j (σ j)) (f l (σ l))
  triangles:NoTriangle p a (fun i=>f i (σ i)) c

variable {σ:ι→κ}

omit [Fact p.Prime] in
theorem network (ha:0<a) (B:∀i,c i≤D) (G:∀i,Group p a m (c i) (f i))
    (S:Separated p a D (fun i=>f i (σ i)))
    (P:Across p a (fun i=>f i (σ i)) c) (T:NoTriangle p a (fun i=>f i (σ i)) c):
    Network p a m D f c σ:=
  ⟨B,G,S,fun _ _ _ ij Q=>.inr (wide_of_unit ha (P _ _ ij Q)),T⟩

omit [Fact p.Prime] in
theorem fromReady (E:Ready p a m D f c) (am:a<m):∃σ,Network p a m D f c σ:=by
  obtain ⟨σ,S⟩:=E.choose am
  have K (i j:ι) (ij:i≠j):¬Bad p a (fun i=>f i (σ i)) c i j:=by
    intro N
    rcases le_total (c i) (c j) with Q|Q
    · exact N.2 (S _ _ ij Q)
    exact N.1 (S _ _ ij.symm Q).symm
  exact ⟨σ,E.bound,E.group,S.separated E.bound,fun _ _ _ ij Q=>False.elim (K _ _ ij Q),
    fun _ _ _ ij _ _ Q=>False.elim (K _ _ ij Q)⟩

theorem Network.movable (E:Network p a m D f c σ):Movable r s p a m D f c σ:=by
  refine ⟨E.bound,E.group,E.sep,?_⟩
  intro i j l ij il jl _ L
  exact forks L E.sep ij il jl (E.edges _ _ _ ij) (E.edges _ _ _ jl)
    (E.edges _ _ _ il.symm) (E.triangles _ _ _ ij il jl)

theorem Network.project (co:(r*s).Coprime p)
    (H:Cap (r*p^m) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (E:Network p a m D f c σ) (am:a≤m):
    Cap (r*p^a) (s*p^(a+D)) (fun i=>f i (σ i)):=
  E.movable.project co H I am

#print axioms fromReady
#print axioms Network.project

end Pivot

end Torus.Compression
