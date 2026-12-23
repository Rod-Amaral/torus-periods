import TorusFiveArborDoubleAvoid
namespace Torus.Projection.Box.Cycle.Pattern
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {M:Site→ℕ} {x y z:Item M}

structure Factors (M:Site→ℕ):Prop where
  big:∀d,1<M d
  left:(M 0).Coprime (M 1)
  right:(M 0*M 1).Coprime (M 2)

def Match (r n:ℕ) (A B:Point):Prop:=
  A.1 ≡ B.1 [ZMOD r] ∧ A.2 ≡ B.2 [ZMOD n]

theorem joint (C:r.Coprime t) (n:ℕ) (A B:Point):
    ∃P:Point,Match r (r^n) P A ∧ Match t (t^n) P B:=by
  obtain ⟨P,U,V,W,X⟩:=glue ((C.mul_right (C.pow_right n)).mul_left
    ((C.pow_left n).mul_right ((C.pow_left n).pow_right n))) A B
  exact ⟨P,⟨U,V⟩,W,X⟩

theorem lower {A B C:Point} (D:r∣t) (E:k∣l) (H:Match t l A B) (J:Match r k B C):
    Match r k A C:=
  ⟨(H.1.of_dvd (Int.ofNat_dvd.mpr D)).trans J.1,(H.2.of_dvd (Int.ofNat_dvd.mpr E)).trans J.2⟩

theorem Factors.assemble (K:Factors M) (n:ℕ) (A:Site→Point):
    ∃P:Point,∀d,Match (M d) (M d^n) P (A d):=by
  obtain ⟨Q,H,U⟩:=joint K.left n (A 0) (A 1)
  obtain ⟨P,R,T⟩:=joint K.right n Q (A 2)
  refine ⟨P,fun d=>?_⟩
  fin_cases d
  · exact lower (dvd_mul_right _ _) (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _) R H
  · exact lower (dvd_mul_left _ _) (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _) R U
  exact T

def Realizes (h:ℕ) (f:Item M→Point):Prop:=
  ∀x d,Match (M d) (M d^height h) (f x) (localPt h x d)

theorem realize (K:Factors M) (h:ℕ):∃f:Item M→Point,Realizes h f:=by
  choose f H using fun x:Item M=>K.assemble (height h) (localPt h x)
  exact ⟨f,H⟩

theorem factor (M:Site→ℕ) (d:Site):M d∣size M:=by
  unfold size
  fin_cases d
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact dvd_mul_left _ _

theorem Realizes.cap {f:Item M→Point} (T:Realizes h f) (L:size M≤2^h):
    Cap (size M) (size M^height h) f:=by
  intro x y z A B C H
  apply avoid L A B C
  intro d
  have I:=factor M d
  have U:=Int.ofNat_dvd.mpr I
  have V:=Int.ofNat_dvd.mpr (pow_dvd_pow_of_dvd I (height h))
  obtain ⟨a,b,c,e,P,Q,R,S⟩:=H
  exact line_congr (T x d).1 (T x d).2 (T y d).1 (T y d).2 (T z d).1 (T z d).2
    ⟨a,b,c,e,P.of_dvd U,Q.of_dvd V,R.of_dvd U,S.of_dvd V⟩

#print axioms Realizes.cap

end Torus.Projection.Box.Cycle.Pattern
