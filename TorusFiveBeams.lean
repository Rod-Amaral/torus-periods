import TorusAverageDigit

/-! Through a largest group of matching labels, the total deficit is small. -/
namespace Torus.Concentration
open Finset Tall Average
variable {q P : ℕ} [Fact q.Prime] {ι : Type}

def cell (V : Finset ι) (R d : ι → ZMod q) (r z : ZMod q) :=
  part (part V R r) d z

def beam (V : Finset ι) (R d : ι → ZMod q) (r z c : ZMod q) :=
  part V (turn R d c) (r-c*z)

variable {V : Finset ι} {R d : ι → ZMod q} {r z c : ZMod q}

omit [Fact q.Prime] in
theorem mem_cell {i : ι} : i ∈ cell V R d r z ↔ i ∈ V ∧ R i = r ∧ d i = z := by
  simp only [cell,mem_part,and_assoc]

theorem in_beam (c : ZMod q) : cell V R d r z ⊆ beam V R d r z c := by
  intro i hi
  obtain ⟨h,a,b⟩ := mem_cell.mp hi
  exact mem_part.mpr ⟨h,by rw [turn,a,b]⟩

theorem crossing {i : ι} (h : i ∈ V) (ne : R i ≠ r) (nd : d i ≠ z) :
    ∃ c ∈ slopes q, i ∈ beam V R d r z c := by
  let c := (R i - r)/(d i - z)
  have hc : c*(d i-z) = R i-r := div_mul_cancel₀ _ (sub_ne_zero.mpr nd)
  have nc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr nd)
  exact ⟨c,mem_erase.mpr ⟨nc,mem_univ _⟩,mem_part.mpr ⟨h,by unfold turn; linear_combination -hc⟩⟩

theorem count_slopes (q : ℕ) [NeZero q] : (slopes q).card = q-1 := by
  rw [slopes,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

theorem allowance (rows : ∀ u, P ≤ (part V R u).card+4)
    (peak : ∀ u v, (cell V R d u v).card ≤ (cell V R d r z).card)
    (cap : ∀ c, (beam V R d r z c).card ≤ P) :
    (∑ c ∈ slopes q, (P-(beam V R d r z c).card)) ≤ 4*(slopes q).card := by
  classical
  let A := (cell V R d r z).card
  let W := V.filter fun i => R i ≠ r ∧ d i ≠ z
  let U := (univ : Finset (ZMod q)).erase r
  have usz : U.card = (slopes q).card := by
    rw [count_slopes,show U = univ.erase r by rfl,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have low (u) (hu : u ∈ U) : P ≤ (part W R u).card + (A+4) := by
    have ne := (mem_erase.mp hu).1
    have inc : part V R u ⊆ part W R u ∪ cell V R d u z := by
      intro i hi
      obtain ⟨vi,ri⟩ := mem_part.mp hi
      by_cases h : d i = z
      · exact mem_union_right _ (mem_cell.mpr ⟨vi,ri,h⟩)
      exact mem_union_left _ (mem_part.mpr ⟨mem_filter.mpr ⟨vi,ri ▸ ne,h⟩,ri⟩)
    have le := (card_le_card inc).trans (card_union_le _ _)
    have := rows u
    have : (cell V R d u z).card ≤ A := peak _ _
    omega
  have sum := sum_le_sum low
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,usz] at sum
  have totalW : ∑ u ∈ U, (part W R u).card ≤ W.card :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => Nat.zero_le _)).trans
      (total W R).le
  let B (c) := (beam V R d r z c).filter fun i => R i ≠ r
  have cover : W ⊆ (slopes q).biUnion B := by
    intro i hi
    obtain ⟨vi,ri,di⟩ := mem_filter.mp hi
    obtain ⟨c,hc,h⟩ := crossing vi ri di
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨h,ri⟩⟩
  have upper := (card_le_card cover).trans card_biUnion_le
  have cost (c) (_ : c ∈ slopes q) :
      (P-(beam V R d r z c).card)+(B c).card+A ≤ P := by
    have dis : Disjoint (B c) (cell V R d r z) :=
      disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2 (mem_cell.mp h').2.1
    have h := card_le_card (union_subset (show B c ⊆ beam V R d r z c from filter_subset _ _) (in_beam (r:=r) (z:=z) c))
    rw [card_union_of_disjoint dis] at h
    have := cap c
    unfold A
    omega
  have both := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at both
  rw [Nat.mul_add,Nat.mul_comm _ 4] at sum
  omega

#print axioms allowance
end Torus.Concentration
