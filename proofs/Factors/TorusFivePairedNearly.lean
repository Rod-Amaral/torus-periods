import TorusFivePairedSparse

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

theorem Column.step (f : Column B z b F) (odd : 2<p) (hi : k≤a) {u : ℤ}
    {U : Finset (ZMod p)} (size : W a<U.card) (same : ∀ r∈U, Agree k u (B.y (F r))) :
    ∃ v : ℤ, ∃ V ⊆ U, U.card≤V.card+2 ∧ ∀ r∈V, Agree (k+1) v (B.y (F r)) := by
  let S := U.filter fun r => Agree (k+1) u (B.y (F r))
  let T := U.filter fun r => ¬Agree (k+1) u (B.y (F r))
  have card : S.card+T.card=U.card := card_filter_add_card_filter_not ..
  by_cases small : T.card≤2
  · exact ⟨u,S,filter_subset _ _,by omega,fun _ e => (mem_filter.mp e).2⟩
  have ht (r) (hr : r∈T) : Agree k u (B.y (F r)) ∧ ¬Agree (k+1) u (B.y (F r)) :=
    ⟨same r (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
  have sm : S.card≤2 := by
    by_contra! h
    have d : Fork B z b k u S T :=
      ⟨hi,⟨F,f,fun _ e => (mem_filter.mp e).2,ht⟩,h,by omega⟩
    exact (Nat.not_le_of_lt size) (d.sparse odd f same)
  exact ⟨u+2^k,T,filter_subset _ _,by omega,fun r h => (flip (ht r h).1 (ht r h).2).symm⟩

theorem Column.nearly (f : Column B z b F) (odd : 2<p) (big : W a+2*a<p)
    (hi : k≤a+1) : ∃ v : ℤ, ∃ U : Finset (ZMod p), p≤U.card+2*k ∧
      ∀ r∈U, Agree k v (B.y (F r)) := by
  induction k with
  | zero =>
    refine ⟨0,univ,by simp [ZMod.card],?_⟩
    intro r _
    rw [Agree,pow_zero]
    exact Int.modEq_one
  | succ k ih =>
    obtain ⟨u,U,size,e⟩ := ih (by omega)
    obtain ⟨v,V,_,n,h⟩ := f.step odd (show k≤a by omega) (by omega : W a<U.card) e
    exact ⟨v,V,by omega,h⟩

#print axioms Column.nearly
end Torus.Paired
