import TorusFiveCenter

/-! Bounding the total number of entries of one third digit in a block. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

def total (c : K) := ∑ i, G.mass c i
def triples (c : K) := univ.filter (fun i => 3 ≤ G.mass c i)
def quads (c : K) := univ.filter (fun i => 4 ≤ G.mass c i)

theorem triple : i ∈ G.triples c ↔ 3 ≤ G.mass c i := by simp [triples]
theorem quad : i ∈ G.quads c ↔ 4 ≤ G.mass c i := by simp [quads]
theorem nested (c : K) : G.quads c ⊆ G.triples c :=
  fun _ h => G.triple.mpr ((by decide : 3 ≤ 4).trans (G.quad.mp h))

theorem coarse (c : K) (small : ∀ i, G.mass c i ≤ 4) :
    G.total c ≤ 10+(G.triples c).card+(G.quads c).card := by
  calc G.total c
    _ ≤ ∑ i, (2 + (if 3 ≤ G.mass c i then 1 else 0) +
        (if 4 ≤ G.mass c i then 1 else 0) : ℕ) := by
      apply sum_le_sum
      intro i _
      have := small i
      split_ifs <;> omega
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,
        ← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
      rfl

theorem limit17 (ht : Valid T) (w : ∀ j, ∃ l, G.val j l ≠ c)
    (small : ∀ i, G.mass c i ≤ 4) (ext : 2 ≤ (G.slants c).card) :
    G.total c ≤ 17 := by
  by_contra! h
  have n := G.coarse c small
  have bound : (G.triples c).card ≤ 5 :=
    (card_le_card (subset_univ _)).trans (by rw [card_univ,ZMod.card])
  have sub := card_le_card (G.nested c)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (G.quads c).card)
  obtain ⟨b,f⟩ := G.same_fourth ht (S:=G.triples c) w (fun _ hj => G.triple.mp hj)
    (by omega) ⟨_,G.nested c hi⟩
  have e := G.terminal_size ht (S:=G.quads c) (fun j hj => f j (G.nested c hj))
    (fun _ hj => G.triple.mp (G.nested c hj)) (fun _ hj => by have := G.quad.mp hj;omega) hi
  have := e.2 (G.quad.mp hi)
  omega

theorem limit14 (ht : Valid T) (w : ∀ j, ∃ l, G.val j l ≠ c)
    (small : ∀ i, G.mass c i ≤ 4) (ext : 3 ≤ (G.slants c).card) :
    G.total c ≤ 14 := by
  by_contra! h
  have n := G.coarse c small
  have sub := card_le_card (G.nested c)
  have bound : (G.triples c).card ≤ 5 :=
    (card_le_card (subset_univ _)).trans (by rw [card_univ,ZMod.card])
  have big : 3 ≤ (G.triples c).card := by omega
  have mid (i) (hi : i ∈ G.triples c) :=
    G.capped ht w (S:=G.triples c) (fun _ hj => G.triple.mp hj) (by omega)
      (fun _ hj => by have := G.triple.mp hj;omega) hi
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (G.triples c).card)
  have := (mid i hi).1
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < (G.quads c).card)
  have := (mid j (G.nested c hj)).2 (G.quad.mp hj)
  omega

#print axioms limit17
#print axioms limit14
end Torus.Five.Profile.Band
