import TorusFiveResetRestore

namespace Torus.Paired
open Finset
open scoped Classical

theorem pack {ι α : Type} (X : ι → ℤ) (L : ι → ℕ) (T : ι → Finset α)
    (U : Finset ι) (V : Finset α) (sub : ∀ i∈U,T i ⊆ V)
    (bound : ∀ i∈U, (U.filter fun j => Agree (L i) (X i) (X j)).card ≤ (T i).card)
    (apart : ∀ i∈U,∀ j∈U,L i≤L j → ¬Agree (L i) (X i) (X j) → Disjoint (T i) (T j)) :
    U.card≤V.card := by
  induction U using Finset.strongInductionOn generalizing V with
  | _ U ih =>
    by_cases non : U.Nonempty
    · obtain ⟨i,hi,least⟩ := exists_min_image U L non
      let S := U.filter fun j => Agree (L i) (X i) (X j)
      have small : U \ S ⊂ U := by
        refine ⟨sdiff_subset,?_⟩
        intro e
        exact (mem_sdiff.mp (e hi)).2 (mem_filter.mpr ⟨hi,by rfl⟩)
      have le : (U \ S).card≤(V \ T i).card := by
        apply ih _ small
        · intro j hj a ha
          obtain ⟨uj,nj⟩ := mem_sdiff.mp hj
          have out : ¬Agree (L i) (X i) (X j) := fun h => nj (mem_filter.mpr ⟨uj,h⟩)
          exact mem_sdiff.mpr ⟨sub j uj ha,fun e =>
            disjoint_left.mp (apart i hi j uj (least j uj) out) e ha⟩
        · intro j hj
          exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (bound j (mem_sdiff.mp hj).1)
        intro j hj k hk
        exact apart j (mem_sdiff.mp hj).1 k (mem_sdiff.mp hk).1
      have plus : U.card=(U \ S).card+S.card := (card_sdiff_add_card_eq_card (filter_subset _ _)).symm
      rw [plus]
      exact (Nat.add_le_add le (bound i hi)).trans_eq (card_sdiff_add_card_eq_card (sub i hi))
    rw [not_nonempty_iff_eq_empty.mp non,card_empty]
    exact Nat.zero_le _

#print axioms pack
end Torus.Paired
