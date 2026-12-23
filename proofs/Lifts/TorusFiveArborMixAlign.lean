import TorusFiveArborMixRigid
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

open Torus.Mirror Torus.Mirror.Spin Torus.TwoRows
variable {e h:ZMod p→ι}

open Torus.Mirror.Spin.Mixing
variable {S T:Finset (ZMod p)} {c₀ l₀:ℕ}

omit [Fact p.Prime] in
theorem At.diff (X:At f z A x i) (Y:At f z B y j) (N:A y≠B y):i≠j:=by
  intro E
  subst j
  have K:x=y:=X.1.symm.trans Y.1
  subst x
  exact N (X.2.2.symm.trans Y.2.2)

theorem legal (C:(p*p^2).Coprime (m*n)) (H:Cap (p*m) (p^2*n) f)
    (L:∀x∈S,At f z A x (e x)) (R:∀x∈T,At f z B x (h x)):
    Mixing.Safe m n A B (f ∘ e) (f ∘ h) S T:=by
  intro x X y Y N v I E D G
  exact H _ _ _ ((L x X).ne (L y Y) N) ((L x X).diff (R v I) E) ((L y Y).diff (R v I) E)
    ((Torus.split C _ _ _).mpr ⟨(L x X).line (L y Y) (R v I) D,G⟩)

theorem align (C:(p*p^2).Coprime (m*(q^b*s))) (H:Cap (p*m) (p^2*(q^b*s)) f)
    (Q:q.Prime) (M:0<m*s) (G:q∣m*s)
    (AA:Arc (Parabola.graph A)) (BB:Arc (Parabola.graph B))
    (P:Enough p (c₀*(m*s)) l₀)
    (I:Narrow m c₀ (f ∘ e) S) (J:Narrow m c₀ (f ∘ h) T)
    (D:p≤S.card+l₀) (E:p≤T.card+l₀)
    (L:∀x∈S,At f z A x (e x)) (R:∀x∈T,At f z B x (h x)):A=B:=
  Mixing.rigid AA BB P Q M G I J D E (legal C H L R) (legal C H R L)

#print axioms align

end Torus.Projection.Box.Copies.Secant
