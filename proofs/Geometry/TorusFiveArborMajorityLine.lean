import TorusFiveArborPivotPeriod
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

theorem matchAt (G:Gap p a D A B) (F:First p A B C) (I:First p A C B)
    (L:Line (p^a) (p^(a+D)) A B C) (am:a≤m):
    ∃W:ℤ,¬(p:ℤ)∣W ∧ C.1-A.1≡W*(B.1-A.1) [ZMOD (p:ℤ)^a] ∧
      C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^(m+D)]:=by
  obtain ⟨R,P,Q⟩:=coordinate G F L
  obtain ⟨j,J,X,Y⟩:=G
  obtain ⟨h,H,E⟩:=order_below Y
  obtain ⟨W,V⟩:=ratio E (F _ E.1) (m+D)
  have Z:=V.of_dvd (pow_dvd_pow _ (Nat.add_le_add_right am D))
  refine ⟨W,?_,P.trans ?_,V⟩
  · intro N
    apply E.2
    apply I
    apply (Z.of_dvd (pow_dvd_pow _ (show h+1≤a+D by omega))).dvd_iff.mpr
    rw [pow_succ']
    exact mul_dvd_mul N E.1
  have K:=Int.modEq_iff_dvd.mp (Q.symm.trans Z)
  rw [←sub_mul] at K
  rw [Int.modEq_iff_dvd,←sub_mul]
  apply remove E
  rw [show (W-R)*(B.1-A.1)*(B.2-A.2)=(W-R)*(B.2-A.2)*(B.1-A.1) by ring]
  apply dvd_trans (pow_dvd_pow _ (show a+h≤a+D+j by omega))
  rw [pow_add _ (a+D)]
  exact mul_dvd_mul K X

theorem finish (G:Gap p a D A B) (am:a≤m)
    (P:C.1-A.1≡W*(B.1-A.1) [ZMOD (p:ℤ)^m])
    (Q:C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^(m+D)]) (n:ℕ):
    Line (p^m) (p^n) A B C:=by
  have L:Adjustable p a D (B.1-A.1) (B.2-A.2):=
    G.adjustable (R:=1) (by simp) (by simp)
  obtain ⟨t,K,U⟩:=L m am _ (Int.modEq_iff_dvd.mp Q.symm) n
  refine ⟨1,W+t,B.1-A.1,B.2-A.2,by simp,by simp,?_,?_⟩
  · rw [Int.natCast_pow,add_mul]
    exact P.trans (by simpa only [add_zero] using
      (Int.modEq_zero_iff_dvd.mpr K).symm.add_left (W*(B.1-A.1)))
  rw [Int.natCast_pow,add_mul]
  simpa only [add_sub_cancel] using U.symm.add_left (W*(B.2-A.2))

#print axioms matchAt
#print axioms finish

end Majority

end Pivot

end Torus.Compression
