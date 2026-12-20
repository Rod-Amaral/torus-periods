import TorusFiveRange

/-! A line through a triple cell meets at most four further points when the
    other rows are nonconstant. Equality forces all four into the same row. -/
namespace Torus.Five.Profile
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {m : K → ℕ} {i : K}

def rest (i : K) := (univ : Finset K).erase i

theorem mem_rest {j : K} : j ∈ rest i ↔ j ≠ i := by simp [rest]

theorem triple_bound (h : Rules m) (heavy : 3 ≤ m i)
    (low : ∀ j ∈ rest i, m j ≤ 4) :
    (∑ j ∈ rest i, m j) ≤ 4 ∧
    ((∑ j ∈ rest i, m j) = 4 → ∀ j ∈ rest i, 4 ∣ m j) := by
  by_cases e : ∃ j ∈ rest i, 0 < m j
  · obtain ⟨j,hj,pj⟩ := e
    have ji := mem_rest.mp hj
    by_cases q : ∃ k ∈ rest i, j ≠ k ∧ 0 < m k
    · obtain ⟨k,hk,jk,pk⟩ := q
      have ki := mem_rest.mp hk
      have sub : ({j,k}:Finset K) ⊆ rest i := by
        intro x hx
        rw [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
      have eq : ∑ x ∈ rest i, m x = m j + m k := by
        rw [← sum_subset sub,sum_insert (by simp [jk]),sum_singleton]
        intro x hx xn
        simp only [mem_insert,mem_singleton,not_or] at xn
        exact Nat.eq_zero_of_not_pos fun px =>
          (show ¬m i ≤ 2 by omega) (h.two j k x i jk (Ne.symm xn.1) (Ne.symm xn.2)
            ji.symm ki.symm (mem_rest.mp hx).symm pj pk px)
      have := h.three i j k ji.symm ki.symm jk (by omega) pj pk
      exact ⟨by omega,by intro u;omega⟩
    have z (x : K) (hx : x ∈ rest i) (ne : j ≠ x) : m x=0 :=
      Nat.eq_zero_of_not_pos fun p => q ⟨x,hx,ne,p⟩
    rw [sum_eq_single_of_mem j hj (fun x hx ne => z x hx ne.symm)]
    refine ⟨low j hj,?_⟩
    intro eq x hx
    by_cases ne : j=x
    · rw [← ne,eq]
    rw [z x hx ne]
    exact dvd_zero _
  have z (x : K) (hx : x ∈ rest i) : m x=0 :=
    Nat.eq_zero_of_not_pos fun p => e ⟨x,hx,p⟩
  rw [sum_eq_zero z]
  exact ⟨by decide,by intro u;omega⟩

theorem mass (f : K → K) (a b : K) (bn : b ≠ 0) :
    ∑ s : K, (fiber f (a+s*b)).card = 5 := by
  let g : K ≃ K := Equiv.ofBijective (fun s => a+s*b) (Finite.injective_iff_bijective.mp
    (fun _ _ h => mul_right_cancel₀ bn (add_left_cancel h)))
  have eq := g.sum_comp (fun y => (fiber f y).card)
  have w : Set.MapsTo f (univ : Finset K) (univ : Finset K) := fun i _ => mem_univ _
  have q := card_eq_sum_card_fiberwise w
  rw [card_univ,ZMod.card] at q
  exact eq.trans q.symm

#print axioms triple_bound
#print axioms mass
end Torus.Five.Profile
