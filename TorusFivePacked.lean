import TorusFiveSpread

/-! A five-direction count forces a value of multiplicity at least four
    in at least one of any two rows. -/
namespace Torus.Five.Profile.Density
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {n : K → K → ℕ} {p : K → K} {i j k : K}

theorem first (h : Peak n p) (ji : j ≠ i) :
    1 ≤ (spread n p i j).card ∧ (n j (p j) < 4 → 2 ≤ (spread n p i j).card) := by
  have E : (spread n p i j).card = (univ.filter fun z => 2 ≤ n j z).card := by
    apply card_image_of_injective
    intro a b eq
    have e := congrArg (fun r : K => r*(j-i)) eq
    simp only [div_mul_cancel₀ _ (sub_ne_zero.mpr ji)] at e
    exact sub_left_inj.mp e
  rw [E]
  have m : p j ∈ univ.filter (fun z => 2 ≤ n j z) := mem_filter.mpr ⟨mem_univ _,h.big j⟩
  refine ⟨card_pos.mpr ⟨_,m⟩,fun small => ?_⟩
  obtain ⟨z,ne,hz⟩ := h.extra j small
  exact one_lt_card.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,_,m,ne⟩

theorem packed (h : Peak n p) (law : regular n) (no : ¬ crowded n)
    (hi : 3 ≤ n i (p i)) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
    (a : n j (p j)<4) (b : n k (p k)<4) : False := by
  let S := univ.erase i
  have mj : j ∈ S := mem_erase.mpr ⟨ji,mem_univ _⟩
  have mk : k ∈ S := mem_erase.mpr ⟨ki,mem_univ _⟩
  have more : ∑ v ∈ S, (1+(if j=v then 1 else 0)+(if k=v then 1 else 0) : ℕ) ≤ 5 := by
    apply le_trans _ (total law no i hi)
    apply sum_le_sum
    intro v hv
    have l := first h (mem_erase.mp hv).1
    by_cases vj : j=v
    · subst v
      simpa [jk.symm] using l.2 a
    by_cases vk : k=v
    · subst v
      simpa [jk] using l.2 b
    simpa [vj,vk] using l.1
  have size : S.card=4 := by unfold S;rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  simp [sum_add_distrib,mj,mk,size] at more

theorem four (h : Peak n p) (law : regular n) (no : ¬ crowded n)
    (hi : 3 ≤ n i (p i)) (jk : j ≠ k) : 4 ≤ n j (p j) ∨ 4 ≤ n k (p k) := by
  by_contra! e
  let S := ((univ.erase i).erase j).erase k
  have mass : 1 < S.card := by
    have hj := pred_card_le_card_erase (s:=univ.erase i) (a:=j)
    have hk := pred_card_le_card_erase (s:=(univ.erase i).erase j) (a:=k)
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at hj
    unfold S
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp mass
  have small (v : K) (m : v ∈ S) : v ≠ i ∧ n v (p v) < 4 := by
    simp only [S,mem_erase] at m
    exact ⟨m.2.2.1,lt_of_not_ge (fun ge => packed h law no (by omega : 3 ≤ n v (p v))
      m.2.1.symm m.1.symm jk e.1 e.2)⟩
  exact packed h law no hi (small x hx).1 (small y hy).1 xy (small x hx).2 (small y hy).2

#print axioms four
end Torus.Five.Profile.Density
