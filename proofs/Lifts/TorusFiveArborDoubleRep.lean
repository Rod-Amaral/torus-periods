import TorusFiveArborDoubleLift
namespace Torus.Projection.Box.Cycle.Pattern
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {M:Site→ℕ} {x y z:Item M}

def rep (K:Factors M) (i:Kind):Item M:=
  ((entry i).testBit 3,fun d=>⟨(lane i d).toNat,by
    have H:=K.big d
    cases lane i d <;>simp <;>omega⟩)

theorem origin (K:Factors M) (i:Kind):kind (rep K i)=i:=by
  have E (d:Site):zone ((rep K i).2 d)=lane i d:=by
    have Q:∀b:Bool,decide (b.toNat≠0)=b:=by decide
    exact Q _
  unfold kind
  rw [E,E,E]
  exact restore i

theorem digits {f:Item M→Point} (K:Factors M) (T:Realizes h f) (i:Kind) (d:Site):
    Match (M d) (M d) (f (rep K i)) ((lane i d).toNat,(tag i d 0).toNat):=by
  refine ⟨(T _ _).1,?_⟩
  have E:0<height h:=by unfold height;omega
  have D:=Int.ofNat_dvd.mpr (dvd_pow_self (M d) E.ne')
  apply ((T (rep K i) d).2.of_dvd D).trans
  have U:=first (M d) (code (rep K i) d) E
  simpa only [localPt,code,origin,put,ite_eq_left (show 0<3 by decide)] using U

def Select (r:ℕ) (g P:Point):Prop:=P.1 ≡ g.1*P.2+g.2 [ZMOD r]

theorem two_points (r:ℕ) (X Y:ℤ) (b c:Bool) (L:X=Y ∨ b≠c):
    ∃g:Point,Select r g (X,b.toNat) ∧ Select r g (Y,c.toNat):=by
  rcases L with rfl|D
  · exact ⟨(0,X),by simp [Select]⟩
  cases b <;> cases c
  · contradiction
  · exact ⟨(Y-X,X),by simp [Select]⟩
  · exact ⟨(X-Y,Y),by simp [Select]⟩
  contradiction

theorem Select.change {A B g g₁:Point} (H:Select r g A) (U:Match r r B A)
    (V:Match r r g₁ g):Select r g₁ B:=
  (U.1.trans H).trans ((V.1.mul U.2).add V.2).symm

theorem combine {X Y:ℤ} (co:r.Coprime t)
    (H:X ≡ Y [ZMOD r]) (J:X ≡ Y [ZMOD t]):X ≡ Y [ZMOD ↑(r*t:ℕ)]:=by
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using co)).mp ⟨H,J⟩

theorem together {A g:Point} (K:Factors M) (H:∀d,Select (M d) g A):Select (size M) g A:=
  combine K.right (combine K.left (H 0) (H 1)) (H 2)

#print axioms digits

end Torus.Projection.Box.Cycle.Pattern
