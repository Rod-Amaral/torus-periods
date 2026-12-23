import TorusFiveArborPivotRowGroup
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

def Clash (p a:ℕ) (w:ℕ→ℤ) (e:ℕ→ℕ) (x y:ℕ):Prop:=
  ¬Fast p a (e x) w x y ∧ ¬Fast p a (e y) w x y

structure Selection (p a m D:ℕ) (z w:ℕ→ℤ) (e:ℕ→ℕ):Prop where
  lip:Lip p w
  get:∀x<p^a,∃u<p^m,x≡u [MOD p^a] ∧ w x=z u
  bound:∀x<p^a,e x≤D
  deep:∀x<p^a,DeepAt p a m (e x) z x
  short:Short p a D w
  across:∀x<p^a,∀y<p^a,x≠y → Clash p a w e x y → ¬x≡y [MOD p]
  triangles:∀x<p^a,∀y<p^a,∀l<p^a,x≠y → x≠l → y≠l →
    Clash p a w e x y → Clash p a w e y l → ¬Clash p a w e l x

def row (z:ℕ→ℤ) (σ:Fin (p^a)→Fin (p^k)) (x:Fin (p^a)):Point:=points z x (σ x)

omit [Fact p.Prime] in
theorem matchGap (G:Gap p a d (graph p a w x) (graph p a w y))
    (M:∀i:Fin (p^a),w i.val=z (index i (σ i))):
    Gap p a d (row z σ x) (row z σ y):=by
  have K (x:Fin (p^a)):(graph p a w x).2≡(row z σ x).2 [ZMOD (p:ℤ)^(a+d)]:=by
    simp [graph,row,points,Tree.pt,M]
  exact ((G.change (C:=row z σ y) (level _ _) (K y)).symm.change
    (C:=row z σ x) (level _ _) (K x)).symm

theorem Selection.net (ha:0<a) (S:Selection p a (a+k) D z w e):
    ∃σ:Fin (p^a)→Fin (p^k),(∀i,w i.val=z (index i (σ i))) ∧
      Network p a (a+k) D (points z) (fun i=>e i.val) σ:=by
  have K (i:Fin (p^a)):∃u:Fin (p^k),w i.val=z (index i u):=by
    obtain ⟨v,V,L,J⟩:=S.get _ i.isLt
    obtain ⟨u,Q⟩:=covers i v V L
    exact ⟨u,by rwa [Q]⟩
  choose σ M using K
  have map (i j:Fin (p^a)) (ij:i≠j) (N:Bad p a (row z σ) (fun i=>e i.val) i j):
      Clash p a w e i.val j.val:=
    ⟨fun Q=>N.1 (matchGap ((fast ij).mpr Q) M),fun Q=>N.2 (matchGap ((fast ij).mpr Q) M)⟩
  refine ⟨σ,M,network ha (fun i=>S.bound _ i.isLt)
    (fun i=>group i (S.deep _ i.isLt)) ?_ ?_ ?_⟩
  · intro i j ij
    exact matchGap ((fast ij).mpr (S.short _ i.isLt _ j.isLt)) M
  · intro i j ij N L
    apply S.across _ i.isLt _ j.isLt (fun K=>ij (Fin.ext K)) (map i j ij N)
    have J: index i (σ i)≡index j (σ j) [MOD p]:=by
      rw [←Int.natCast_modEq_iff,Int.modEq_iff_dvd]
      exact L
    exact ((same i (σ i)).of_dvd (dvd_pow_self _ ha.ne')).trans
      (J.trans ((same j (σ j)).symm.of_dvd (dvd_pow_self _ ha.ne')))
  intro i j l ij il jl A B C
  exact S.triangles _ i.isLt _ j.isLt _ l.isLt (fun K=>ij (Fin.ext K))
    (fun K=>il (Fin.ext K)) (fun K=>jl (Fin.ext K)) (map i j ij A) (map j l jl B)
    (map l i il.symm C)

#print axioms Selection.net

end Rows

end Pivot

end Torus.Compression
