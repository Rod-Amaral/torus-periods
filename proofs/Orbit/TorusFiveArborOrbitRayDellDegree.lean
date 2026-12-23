import TorusFiveArborOrbitRayDellWords
namespace Torus.Duplex.Dell
open Finset Forest
open scoped Classical
noncomputable section
variable {α β K L:Type} {n m k h d r a b q:ℕ}

open Polynomial
variable [Field K] {A B:Mat (Polynomial K)}

def short (m:ℕ) (A:Mat (Polynomial K)):Prop:=
  A.a.natDegree≤m ∧ A.b.natDegree≤m ∧ A.c.natDegree≤m ∧ A.d.natDegree≤m

theorem short.sum {p q:Polynomial K} (P:p.natDegree≤m) (Q:q.natDegree≤m):
    (p+q).natDegree≤m:=(natDegree_add_le _ _).trans (max_le P Q)

theorem short.pair {p q:Polynomial K} (P:p.natDegree≤m) (Q:q.natDegree≤n):
    (p*q).natDegree≤m+n:=natDegree_mul_le.trans (Nat.add_le_add P Q)

theorem short.mul (Y:short m A) (Z:short n B):short (m+n) (A.mul B):=by
  obtain ⟨H,I,J,L⟩:=Y
  obtain ⟨P,Q,R,S⟩:=Z
  exact ⟨sum (pair H P) (pair I R),sum (pair H Q) (pair I S),
    sum (pair J P) (pair L R),sum (pair J Q) (pair L S)⟩

theorem short.disc (Y:short m A):A.disc.natDegree≤m+m:=by
  obtain ⟨H,I,J,L⟩:=Y
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_pow,two_mul]
    exact Nat.add_le_add (sum H L) (sum H L)
  apply natDegree_mul_le.trans
  rw [natDegree_ofNat,zero_add]
  exact (natDegree_sub_le _ _).trans (max_le (pair H L) (pair I J))

theorem short.prod_bound {Y:Fin h → Polynomial K × Polynomial K}
    (H:∀i,short 1 (base (Y i))) (w:Word h):short w.length (prod Y w):=by
  induction w with
  | nil=>simp [prod,Mat.one,short]
  | cons i w ih=>
    rw [prod,List.length_cons,add_comm]
    exact (H i).mul ih

end
end Torus.Duplex.Dell
