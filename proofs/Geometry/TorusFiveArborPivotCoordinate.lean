import TorusFiveArborPivotCancel
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

/-- The two fixed points differ at least as early in height as the third
point does from the first. -/
def First (p:ℕ) (A B C:Point):Prop:=
  ∀h,(p:ℤ)^h∣B.2-A.2 → (p:ℤ)^h∣C.2-A.2

omit [Fact p.Prime] in
theorem First.reverse (L:First p A B C):First p B A C:=by
  intro h H
  have K:(p:ℤ)^h∣B.2-A.2:=by rw [←neg_sub];exact dvd_neg.mpr H
  simpa only [sub_add_sub_cancel] using dvd_add (L h K) H

omit [Fact p.Prime] in
theorem first_or (p:ℕ) (A B C:Point):First p A B C ∨ First p A C B:=by
  by_cases H:First p A B C
  · exact .inl H
  unfold First at H
  push Not at H
  obtain ⟨h,K,N⟩:=H
  right
  intro t T
  have B:t≤h:=le_of_not_gt (fun Q=>N ((pow_dvd_pow _ Q.le).trans T))
  exact (pow_dvd_pow _ B).trans K

theorem coordinate (G:Gap p a D A B) (F:First p A B C)
    (L:Line (p^a) (p^(a+D)) A B C):
    ∃W:ℤ,C.1-A.1≡W*(B.1-A.1) [ZMOD (p:ℤ)^a] ∧
      C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^(a+D)]:=by
  obtain ⟨R,T,U,V,P,Q,I,J⟩:=L
  simp only [Int.natCast_pow] at P Q I J
  obtain ⟨j,K,Y,N⟩:=G
  obtain ⟨h,H,E⟩:=order_below N
  obtain ⟨W,M⟩:=ratio E (F _ E.1) (a+D)
  refine ⟨W,?_,M⟩
  have Z:=J.symm.trans (M.trans (Q.mul_left W))
  have Dv:(p:ℤ)^(a+D)∣(W*R-T)*V:=by
    rw [sub_mul,mul_assoc]
    exact Int.modEq_iff_dvd.mp Z
  have O:Exact p h (R*V):=
    ⟨(Q.of_dvd (pow_dvd_pow _ (show h≤a+D by omega))).dvd_iff.mp E.1,
     mt (Q.of_dvd (pow_dvd_pow _ (show h+1≤a+D by omega))).dvd_iff.mpr E.2⟩
  have C₀:=cancel ((P.of_dvd (pow_dvd_pow _ K.le)).dvd_iff.mp Y) O
    (by omega:h≤j+D) Dv
  rw [sub_mul,mul_assoc] at C₀
  exact I.trans ((Int.modEq_iff_dvd.mpr C₀).trans (P.symm.mul_left W))

#print axioms coordinate

end Pivot

end Torus.Compression
