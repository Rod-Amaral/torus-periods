import TorusFiveSplitCount

/-! A sum of periodic functions cannot be nonzero at exactly one corner
of a box whose edges include one period of each summand. -/
namespace Torus.Shear
open Finset

theorem escape {ι : Type} [Fintype ι] (s : Finset ℕ) (u : ℕ → ℤ)
    (F : ι → ℤ → ℤ) (x : ℤ)
    (per : ∀ i, (∀ a, F i a = 0) ∨ ∃ p ∈ s, ∀ a, F i (a+u p) = F i a)
    (nz : ∑ i, F i x ≠ 0) :
    ∃ t ⊆ s, t.Nonempty ∧ ∑ i, F i (x+∑ p ∈ t, u p) ≠ 0 := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    exfalso
    apply nz
    refine sum_eq_zero fun i _ => ?_
    rcases per i with h|⟨p,hp,_⟩
    · exact h x
    simp at hp
  | @insert p s ps ih =>
    by_cases np : ∑ i, F i (x+u p) = 0
    · let G (i : ι) (a : ℤ) := F i a - F i (a+u p)
      have per' : ∀ i, (∀ a, G i a = 0) ∨ ∃ q ∈ s, ∀ a, G i (a+u q) = G i a := by
        intro i
        rcases per i with h|⟨q,hq,h⟩
        · exact .inl (by simp [G,h])
        rcases mem_insert.mp hq with rfl|hs
        · exact .inl (by simp [G,h])
        right
        refine ⟨q,hs,fun a => ?_⟩
        simp only [G,add_right_comm a (u q) (u p),h]
      have ng : ∑ i, G i x ≠ 0 := by simpa only [G,sum_sub_distrib,np,sub_zero] using nz
      obtain ⟨t,ht,tn,ne⟩ := ih G per' ng
      simp only [G,sum_sub_distrib] at ne
      by_cases ze : ∑ i, F i (x+∑ q ∈ t, u q) = 0
      · refine ⟨insert p t,insert_subset_insert p ht,insert_nonempty _ _,?_⟩
        rw [sum_insert (fun h => ps (ht h)),add_comm (u p),← add_assoc]
        intro e
        exact ne (by rw [ze,e,sub_zero])
      exact ⟨t,ht.trans (subset_insert _ _),tn,ze⟩
    exact ⟨{p},singleton_subset_iff.mpr (mem_insert_self _ _),singleton_nonempty _,by simpa using np⟩

#print axioms escape
end Torus.Shear
