import TorusFiveTotal

/-! Counting entries of one third digit over several blocks. -/
namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

def bag (x h : K) := univ.filter (fun v : I => (v.val:K)=x ∧ P.A v=h)

theorem inside_bag : v ∈ P.bag x h ↔ (v.val:K)=x ∧ P.A v=h := by simp [bag]

theorem bag_total (x h : K) : (P.bag x h).card=(P.block x).total h := by
  let G := P.block x
  have ds : Set.PairwiseDisjoint (univ : Finset K) (G.batch h) :=
    fun _ _ _ _ ne => G.batch_disjoint ne h
  have eq : P.bag x h=univ.biUnion (G.batch h) := by
    ext v
    rw [P.inside_bag,mem_biUnion]
    constructor
    · rintro ⟨e,q⟩
      obtain ⟨i,k,rfl⟩ := split_index v e
      exact ⟨i,mem_univ _,mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,q⟩,rfl⟩⟩
    rintro ⟨i,_,m⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp m
    exact ⟨input _ _ _,(mem_filter.mp hk).2⟩
  rw [eq,card_biUnion ds]
  exact sum_congr rfl fun i _ => G.batch_card h i

theorem bag_cap (ht : Valid T) (large : 2 ≤ ((P.block x).slants h).card) :
    (P.bag x h).card ≤ 17 := by
  rw [P.bag_total]
  exact (P.block x).limit17 ht (P.different ht x h) (P.at_most_four ht x h) large

theorem sparse_line (ht : Valid T) (p : P.has x h) (sn : s ≠ 0)
    (one : ∀ t ∈ (P.block x).slants h, t=s)
    (cap : ∀ y, y ≠ x → (P.bag y h).card ≤ 17) : False := by
  let W := (univ : Finset K).erase x
  have size : W.card=4 := by unfold W;rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  have sub : other x ⊆ P.line x h s ∪ W.biUnion (fun y => P.bag y h) := by
    intro v hv
    have d : (v.val:K) ≠ x := (mem_filter.mp hv).2
    by_cases q : P.A v=h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_erase.mpr ⟨d,mem_univ _⟩,P.inside_bag.mpr ⟨rfl,q⟩⟩)
    have e := one _ (P.see d ⟨v,rfl,rfl⟩ q)
    apply mem_union_left _ (P.mem_line.mpr ⟨d,?_⟩)
    rw [← e,div_mul_cancel₀ _ (sub_ne_zero.mpr d)]
    ring
  have bound : (W.biUnion (fun y => P.bag y h)).card ≤ 68 := by
    calc
      _ ≤ ∑ y ∈ W, (P.bag y h).card := card_biUnion_le
      _ ≤ ∑ _ ∈ W, 17 := sum_le_sum (fun y hy => cap _ (mem_erase.mp hy).1)
      _ = 68 := by rw [sum_const,size,smul_eq_mul]
  have ub := (card_le_card sub).trans (card_union_le _ _)
  have := P.line_bound ht p sn
  rw [sizes.1] at ub
  omega

#print axioms sparse_line
end Torus.Five.Profile.Sheet
