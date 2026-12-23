import TorusFiveArborPivotSelect
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Rows
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {c₀:Fin (p^a)→ℕ}

variable {e:ℕ→ℕ} {σ:Fin (p^a)→Fin (p^k)}

theorem Selection.project (ha:0<a) (H:Feasible p (a+k) n z)
    (S:Selection p a (a+k) D z w e):Feasible p a (a+D) w:=by
  obtain ⟨σ,M,N⟩:=S.net ha
  have K:Cap (1*p^(a+k)) (1*p^n) (Function.uncurry (points z :
      Fin (p^a)→Fin (p^k)→Point)):=by simpa only [one_mul] using cap H
  have C:Constant 1 1 (points z : Fin (p^a)→Fin (p^k)→Point):=by
    intro i u v
    simp [Int.modEq_iff_dvd]
  have F:=N.project (by simp) K C.invariant (Nat.le_add_right _ _)
  simp only [one_mul] at F
  have B (i:Fin (p^a)):(graph p a w i).1≡(row z σ i).1 [ZMOD (p^a:ℕ)]:=by
    rw [Int.natCast_pow]
    exact level i (σ i)
  have Y (i:Fin (p^a)):(graph p a w i).2≡(row z σ i).2 [ZMOD (p^(a+D):ℕ)]:=by
    simp [graph,row,points,Tree.pt,M]
  refine ⟨S.lip,?_⟩
  intro i hi j hj l hl ij il jl L
  let x:Fin (p^a):=⟨i,hi⟩
  let y:Fin (p^a):=⟨j,hj⟩
  let o:Fin (p^a):=⟨l,hl⟩
  exact F x y o (fun X=>ij (congrArg Fin.val X)) (fun X=>il (congrArg Fin.val X))
    (fun X=>jl (congrArg Fin.val X)) (line_congr (B x) (Y x) (B y) (Y y) (B o) (Y o) L)

def Works (p a m D:ℕ) (z:ℕ→ℤ):Prop:=∃w e,Selection p a m D z w e

theorem Works.block (ha:0<a) (H:Feasible p (a+k) n z)
    (S:Works p a (a+k) (d+1) z):Block p a (a+(d+1)):=by
  obtain ⟨w,_,M⟩:=S
  exact ⟨d,by omega,w,M.project ha H,M.short⟩

#print axioms Selection.project
#print axioms Works.block

end Rows

end Pivot

end Torus.Compression
