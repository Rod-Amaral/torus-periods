import TorusFiveShadow

/-! A necessary multiplicity test for any projection of a valid table. -/
namespace Torus.Five
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data}

/-- Multiplicity restrictions with no reference to the ordinates. -/
structure Rules (n : K → ℕ) : Prop where
  bound : ∀ i, n i ≤ 5
  three : ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    0 < n x → 0 < n y → 0 < n z → n x+n y+n z ≤ 6
  four : ∀ x y z u, x ≠ y → x ≠ z → x ≠ u → y ≠ z → y ≠ u → z ≠ u →
    0 < n x → n y+n z+n u ≤ 5
  two : ∀ x y v u, x ≠ y → x ≠ v → y ≠ v → u ≠ x → u ≠ y → u ≠ v →
    0 < n x → 0 < n y → 0 < n v → n u ≤ 2
  midpoint : ∀ x y v u w, x ≠ y → x ≠ v → y ≠ v → u ≠ x → u ≠ y → u ≠ v →
    w ≠ x → w ≠ y → w ≠ u → w ≠ v →
    0 < n x → 0 < n y → 2 ≤ n u → 2 ≤ n v → u+v = 2*w
  single : ∀ x y z v u, x ≠ y → x ≠ z → x ≠ v → y ≠ z → y ≠ v → z ≠ v →
    u ≠ x → u ≠ y → u ≠ z → u ≠ v →
    0 < n x → 0 < n y → 0 < n z → 0 < n v → n u ≤ 1

theorem Arc.rules {P : Plane} (h : Arc P) : Rules (fun i => (P i).card) where
  bound i := (card_le_card (subset_univ (P i))).trans (by rw [card_univ,ZMod.card])
  three _ _ _ a b c x y z := h.three a b c (card_pos.mp x) (card_pos.mp y) (card_pos.mp z)
  four _ _ _ _ a b c d e f x := h.four a b c d e f (card_pos.mp x)
  two _ _ _ _ a b c d e f x y v := h.no_triple a b c d e f
    (card_pos.mp x) (card_pos.mp y) (card_pos.mp v)
  midpoint _ _ _ _ _ a b c d e f g j k l x y u v := (h.midpoint a b c d e f g j k l
    (card_pos.mp x) (card_pos.mp y) u v).2
  single _ _ _ _ _ a b c d e f g j k l x y z v := h.single a b c d e f g j k l
    (card_pos.mp x) (card_pos.mp y) (card_pos.mp z) (card_pos.mp v)

theorem View.rules (V : View T) (ht : Valid T) (reg : V.regular)
    {i j : I} (hi : i ∈ V.pts) (hj : j ∈ V.pts) (two : (V.X i:K) ≠ V.X j) :
    Rules (fun a => (V.col a).card) := by
  have eq : (fun a => (V.shadow a).card) = (fun a => (V.col a).card) := by
    funext a
    by_cases ne : (V.X i:K) = a
    · exact V.count ht reg a hj (ne ▸ two.symm)
    exact V.count ht reg a hi ne
  rw [← eq]
  exact (V.arc ht reg).rules

#print axioms View.rules
end Torus.Five
