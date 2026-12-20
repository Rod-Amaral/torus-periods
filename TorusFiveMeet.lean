import TorusFiveLane

/-! The second slope digit is uniquely determined by the two buckets. -/
namespace Torus.Five.Core
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Core T) {i l s t h : K}

def shift (i l h z : K) := (z-h)/(l-i)

theorem shift_inj (il : i ≠ l) (h : K) : Function.Injective (shift i l h) := by
  intro x y he
  have E := congrArg (· * (l-i)) he
  simp only [shift,div_mul_cancel₀ _ (sub_ne_zero.mpr il.symm)] at E
  exact sub_left_inj.mp E

def paired (i l s t h j : K) :=
  let v := shift i l h (G.lane l s t j)
  G.field s t v (through i h v)

theorem includes {k : K} (li : G.B i = s*i+t) (e : G.lane i s t k = h)
    (l j : K) : G.cell i k ⊆ (G.paired i l s t h j).col i := by
  unfold paired
  apply G.include_cell li
  simp [through,e]

theorem opposite (big : G.heavy l) (il : i ≠ l) (ll : G.B l = s*l+t) (h j : K) :
    ( (G.paired i l s t h j).col l ).Nonempty := by
  apply (G.occupied l j big).mono
  unfold paired
  apply G.include_cell ll
  simp only [through,Int.cast_sub,Int.cast_mul,cast_rep]
  have e : shift i l h (G.lane l s t j) * (l-i) = G.lane l s t j-h :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr il.symm)
  linear_combination -e

theorem capacity (ht : Valid T) (ok : s ≠ 0 ∨ G.d = 3) (big : G.heavy l)
    (il : i ≠ l) (li : G.B i = s*i+t)
    (ll : G.B l = s*l+t) (h : K) :
    ∑ k ∈ univ.filter (fun k => G.lane i s t k = h), (G.cell i k).card ≤ 5 := by
  let S := univ.filter fun k => G.lane i s t k = h
  have disjoint : (S : Set K).PairwiseDisjoint (G.cell i) :=
    fun _ _ _ _ ne => G.dis ne
  have sub : S.biUnion (G.cell i) ⊆ (G.paired i l s t h 0).col i := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    exact G.includes li (mem_filter.mp hk).2 l 0 hx
  rw [← card_biUnion disjoint]
  exact (card_le_card sub).trans
    ((G.paired i l s t h 0).cap ht (G.regular ok _ _ _) il (G.opposite big il ll h 0))

#print axioms capacity
end Torus.Five.Core
