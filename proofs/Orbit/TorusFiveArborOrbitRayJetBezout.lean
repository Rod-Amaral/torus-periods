import TorusFiveArborOrbitRayJetSelect

namespace Torus.OrbitRay.Jet
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {K:Type} [Field K] {F G H:Plane K} {u v w:Power} {m n d e:ℕ}

open Module

variable {D:Derivation K (Plane K) (Plane K)} {x y:Bool→K}
  {I:Type} [Fintype I] {w₀:I→Bool→K} {p r s:ℕ}

def probesAt (D:Derivation K (Plane K) (Plane K)) (w:I→Bool→K) (r:ℕ):
    Plane K→ₗ[K] ((I × Fin r)→K) where
  toFun F i:=eval (w i.1) (jet D i.2.val F)
  map_add' A B:=by ext;simp
  map_smul' c A:=by
    ext i
    rw [map_smul,smul_eq_C_mul,map_mul,eval_C];rfl

def evaluate (w:I→Bool→K):Plane K→ₗ[K] (I→K) where
  toFun F i:=eval (w i) F
  map_add' A B:=by ext;simp
  map_smul' c A:=by ext;simp [smul_eq_C_mul]

theorem bezout (pF:Prime F) (dv:¬F∣G) (B:Function.Injective w₀)
    (X:∀i,eval (w₀ i) F=0) (Y:∀i,eval (w₀ i) G=0):
    Fintype.card I≤F.totalDegree*G.totalDegree:=by
  apply countBound pF dv (evaluate w₀)
  · intro U V
    ext i
    change eval (w₀ i) (F*U+G*V)=0
    simp [X,Y]
  intro i
  obtain ⟨J,U,V⟩:=separate_plane B i
  refine ⟨J,?_⟩
  intro j
  change eval (w₀ j) J=_
  by_cases e:i=j
  · subst j
    simp [U]
  simp [V j (Ne.symm e),e]

theorem contact [CharP K p] (hp:0<p) (hr:r≤p) (pF:Prime F) (dv:¬F∣G)
    (DF:D F=0) (B:Function.Injective w₀)
    (X:∀i,eval (w₀ i) F=0) (S:∀i,Regular D (w₀ i)) (Y:∀i,Vanishes D G (w₀ i) r):
    Fintype.card I*r≤F.totalDegree*G.totalDegree:=by
  rw [←Fintype.card_fin r,←Fintype.card_prod]
  apply countBound pF dv (probesAt D w₀ r)
  · intro U V
    ext i
    change eval (w₀ i.1) (jet D i.2.val (F*U+G*V))=0
    rw [map_add,killed DF,map_add,map_mul,X,zero_mul,zero_add]
    exact (Y i.1).mul _ _ i.2.isLt
  rintro ⟨i,j⟩
  obtain ⟨J,A⟩:=jet_separate hp hr B S i j
  refine ⟨J,?_⟩
  rintro ⟨a,b⟩
  change eval (w₀ a) (jet D b.val J)=_
  rw [A a b]
  split_ifs <;>rfl

theorem single_contact [CharP K p] (hp:0<p) (hr:r≤p) (pF:Prime F)
    (DF:D F=0) (X:eval x F=0) (S:Regular D x) (Y:Vanishes D G x r)
    (B:F.totalDegree*G.totalDegree<r):F∣G:=by
  by_contra v
  have E:=contact hp hr pF v DF (w₀:=fun _:Unit=>x) (by intro i j _;exact Subsingleton.elim _ _)
    (fun _=>X) (fun _=>S) (fun _=>Y)
  simp only [Fintype.card_unit,one_mul] at E
  exact B.not_ge E

end
end Torus.OrbitRay.Jet
