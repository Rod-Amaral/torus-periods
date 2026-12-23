import TorusFiveArborPivotCoordinate
import TorusFiveArborGroupProject
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

def Mobile (p a d:ℕ) (A B C:Point):Prop:=
  Gap p a d A B ∨ Gap p a d A C ∨ Gap p a d B C

theorem Mobile.free (G:Mobile p a d A B C)
    (Q:C.1-A.1≡W*(B.1-A.1) [ZMOD (p:ℤ)^a])
    (Z:C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^(a+d)]):
    Adjustable p a d (B.1-A.1) (B.2-A.2):=by
  rcases G with H|H|H
  · exact H.adjustable (R:=1) (by simp) (by simp)
  · exact H.adjustable Q Z
  apply H.adjustable (R:=W-1)
  · simpa only [sub_mul,one_mul,sub_sub_sub_cancel_right] using Q.sub_right (B.1-A.1)
  simpa only [sub_mul,one_mul,sub_sub_sub_cancel_right] using Z.sub_right (B.2-A.2)

theorem one (E:Group p a m d q) (am:a≤m) (dD:d≤D)
    (S:Gap p a D A B) (F:First p A B (q u))
    (M:Mobile p a d A B (q u))
    (L:Line (p^a) (p^(a+D)) A B (q u)) (n:ℕ):
    ∃v,Line (p^m) (p^n) A B (q v):=by
  obtain ⟨W,K,J⟩:=coordinate S F L
  have P:=J.of_dvd (pow_dvd_pow _ (Nat.add_le_add_left dD a))
  obtain ⟨v,t,X,Y⟩:=E.liftAlong am (M.free K P) K P n
  exact ⟨v,1,t,B.1-A.1,B.2-A.2,by simp,by simp,by rwa [Int.natCast_pow],
    by rwa [Int.natCast_pow]⟩

#print axioms one

end Pivot

end Torus.Compression
