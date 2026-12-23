import TorusFiveArborDoubleRep
namespace Torus.Projection.Box.Cycle.Pattern
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {M:Site→ℕ} {x y z:Item M}

theorem link {f:Item M→Point} (K:Factors M) (T:Realizes h f) {i j:Kind}
    (N:i≠j) (D:adjacent i j):Edge (size M) f (rep K i) (rep K j):=by
  have E (d:Site):(↑(lane i d).toNat:ℤ)=(lane j d).toNat ∨ tag i d 0≠tag j d 0:=
    (D d).imp_left (fun H=>by rw [H])
  choose g P Q using fun d=>two_points (M d) _ _ _ _ (E d)
  obtain ⟨G,H⟩:=K.assemble 1 g
  simp only [pow_one] at H
  refine ⟨fun C=>N (by rw [←origin K i,←origin K j,C]),G.1,G.2,?_,?_⟩
  · exact together K (fun d=>(P d).change (digits K T _ _) (H d))
  exact together K (fun d=>(Q d).change (digits K T _ _) (H d))

theorem cycle {f:Item M→Point} (K:Factors M) (T:Realizes h f):Pentagon (size M) f:=by
  obtain ⟨A,B,C,D,E⟩:=circuit
  exact ⟨rep K 0,rep K 1,rep K 10,rep K 3,rep K 14,link K T (by decide) A,
    link K T (by decide) B,link K T (by decide) C,link K T (by decide) D,link K T (by decide) E⟩

theorem obstruction (K:Factors M) (L:size M≤2^h):
    ∃f:Item M→Point,Cap (size M) (size M^height h) f ∧ Pentagon (size M) f ∧
      ¬∃W:Finset (Item M),AffineTest (size M) 1 f W:=by
  obtain ⟨f,T⟩:=realize K h
  have P:=cycle K T
  have G:=T.cap L
  have U:0<size M:=Nat.mul_pos (Nat.mul_pos (by have:=K.big 0;omega)
    (by have:=K.big 1;omega)) (by have:=K.big 2;omega)
  exact ⟨f,G,P,P.obstruct (two_test U G (number M))⟩

#print axioms obstruction

end Torus.Projection.Box.Cycle.Pattern
