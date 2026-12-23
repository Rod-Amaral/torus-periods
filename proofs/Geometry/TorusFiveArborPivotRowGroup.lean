import TorusFiveArborPivotRows
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Rows
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {c₀:Fin (p^a)→ℕ}

omit [Fact p.Prime] in
theorem level (x:Fin (p^a)) (u:Fin (p^k)):
    (x.val:ℤ)≡(index x u:ℤ) [ZMOD (p:ℤ)^a]:=by
  rw [←Int.natCast_pow,Int.natCast_modEq_iff]
  exact same x u

theorem group (x:Fin (p^a)) (E:DeepAt p a (a+k) d z x.val):
    Group p a (a+k) d (points z x : Fin (p^k)→Point):=by
  constructor
  · intro u v
    exact (level x u).symm.trans (level x v)
  · intro u X T
    obtain ⟨i,I,J⟩:=residue p (a+k) X
    have B:(x.val:ℤ)≡(i:ℤ) [ZMOD (p:ℤ)^a]:=
      (level x u).trans (T.trans (J.symm.of_dvd (pow_dvd_pow _ (Nat.le_add_right _ _))))
    rw [←Int.natCast_pow,Int.natCast_modEq_iff] at B
    obtain ⟨v,Q⟩:=covers x i I B
    exact ⟨v,by change (index x v:ℤ)≡X [ZMOD (p:ℤ)^(a+k)];rwa [Q]⟩
  intro u v t A _ Q
  have K:=E _ (below x u) (same x u) _ (below x v) _ A (Int.modEq_iff_dvd.mp Q)
  rw [Int.modEq_iff_dvd]
  change (p:ℤ)^(t+d+1)∣p*z (index x v)-p*z (index x u)
  rw [pow_succ',←mul_sub]
  exact mul_dvd_mul_left _ K

def graph (p a:ℕ) (w:ℕ→ℤ) (x:Fin (p^a)):Point:=pt p w x.val

theorem fast (hx:x≠y):
    Gap p a d (graph p a w x) (graph p a w y) ↔ Fast p a d w x.val y.val:=by
  simp only [Gap,graph,Tree.pt,←mul_sub,pow_succ' (p:ℤ) (_+d),
    Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)]
  constructor
  · rintro ⟨t,_,K,N⟩ j _ J Q
    have P:t≤j:=le_of_not_gt (fun M=>J.2 ((pow_dvd_pow _ M).trans K))
    exact N ((pow_dvd_pow _ (Nat.add_le_add_right P d)).trans Q)
  intro Q
  obtain ⟨j,J,M⟩:=order_below (show ¬(p:ℤ)^a∣(y.val:ℤ)-x.val from fun V=>
    hx (Fin.ext ((mod_nat.mp V).eq_of_lt_of_lt x.isLt y.isLt)))
  exact ⟨j,J,M.1,Q _ J M⟩

#print axioms group
#print axioms fast

end Rows

end Pivot

end Torus.Compression
