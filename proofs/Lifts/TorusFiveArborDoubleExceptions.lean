import TorusFiveArborDoublePartialRep
namespace Torus.Projection.Box.Cycle.Pattern.Anchor
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r s h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {x y z:Item (dims r s)}

theorem join_pair {f:Item (dims r s)→Point} (K:Factors (dims r s)) (T:Board h f) {i j:Cell}
    (N:i≠j) (D:adjacent24 i j):Edge (size (dims r s)) f (refPt K i) (refPt K j):=by
  choose g P Q using aligned D r s
  obtain ⟨G,H⟩:=K.assemble 1 g
  simp only [pow_one] at H
  refine ⟨fun C=>N (by rw [←identity K i,←identity K j,C]),G.1,G.2,?_,?_⟩
  · exact together K (fun d=>(P d).change (keep K T _ _) (H d))
  exact together K (fun d=>(Q d).change (keep K T _ _) (H d))

theorem closed {f:Item (dims r s)→Point} (K:Factors (dims r s)) (T:Board h f):
    Pentagon (size (dims r s)) f:=by
  obtain ⟨A,B,C,D,E⟩:=ring24
  exact ⟨refPt K 0,refPt K 1,refPt K 8,refPt K 3,refPt K 13,join_pair K T (by decide) A,
    join_pair K T (by decide) B,join_pair K T (by decide) C,
    join_pair K T (by decide) D,join_pair K T (by decide) E⟩

theorem two_more (R:1<r) (S:1<s) (C:Nat.Coprime 3 (r*s)) (D:r.Coprime s)
    (L:3*r*s≤2^h):
    0<high r s h ∧ (high r s h).factorization 3=2 ∧
    ∃f:Item (dims r s)→Point,Fintype.card (Item (dims r s))=2*(3*r*s) ∧
      Cap (3*r*s) (high r s h) f ∧ Pentagon (3*r*s) f ∧
      ¬∃W:Finset (Item (dims r s)),AffineTest (3*r*s) 1 f W:=by
  obtain ⟨A,B⟩:=Nat.coprime_mul_iff_right.mp C
  have K:Factors (dims r s):=by
    refine ⟨fun d=>?_,A,B.mul_left D⟩
    fin_cases d
    · exact Nat.one_lt_succ_succ _
    · exact R
    exact S
  obtain ⟨f,T⟩:=build K h
  have P:=closed K T
  have G:=T.cap L
  have U:0<size (dims r s):=by change 0<3*r*s;positivity
  exact ⟨by unfold high;positivity,nine C h,f,number _,G,P,P.obstruct (two_test U G (number _))⟩

#print axioms two_more

end Torus.Projection.Box.Cycle.Pattern.Anchor
