import TorusFiveRepeatRows

/-! Binary digits on repeated private points agree. -/
namespace Torus.BinaryCases.Repeated.Rows
open Finset Tall Average Geo
variable {p : ℕ} {ι : Type} [Fintype ι] (D : Rows p ι)

theorem left_count (hc : ∀ r, (D.S r).card = p+1)
    (u r : Bit) (small : (D.S r ∩ D.S u).card ≤ 1) :
    p + 1 ≤ ((part D.V D.R u).filter fun i => D.G i ∉ D.S r).card + 1 := by
  classical
  have sub : D.S u ⊆ ((part D.V D.R u).filter fun i => D.G i ∉ D.S r).image D.G ∪ (D.S r ∩ D.S u) := by
    intro x hx
    by_cases hr : x ∈ D.S r
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hr,hx⟩))
    rw [D.image] at hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have vi := (D.mem i).mpr ⟨r, hr⟩
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨mem_part.mpr ⟨vi,(mem_part.mp hi).2⟩,hr⟩,rfl⟩))
  exact (hc u).symm.le.trans ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le small)))


theorem fixed_digit [Fact p.Prime] (large : 17 ≤ p)
    (pr : Rigid.Complete p false) (hr : Rigid.Complete p true)
    (ha : ∀ r, Arc (D.S r)) (hc : ∀ r, (D.S r).card = p+1)
    (ne : D.S 0 ≠ D.S 1) :
    ∀ i ∈ D.V, ∀ j ∈ D.V, D.d i = D.d j := by
  classical
  have hp := (Fact.out : p.Prime)
  have ho : 2 < p := by omega
  by_cases small : (D.S 0 ∩ D.S 1).card ≤ 1
  · have diff (u r : Bit) (h : D.S u ≠ D.S r) :
        p + 1 ≤ ((part D.V D.R u).filter fun i => D.G i ∉ D.S r).card + 1 := by
      have ur : u ≠ r := fun e => h (congrArg D.S e)
      apply D.left_count hc
      rcases (show ∀ x y : Bit, x ≠ y → x=0 ∧ y=1 ∨ x=1 ∧ y=0 by decide)
        u r ur with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rwa [inter_comm]
      exact small
    have rows (r : Bit) : p + 1 ≤ (part D.V D.R r).card + 1 := by
      obtain ⟨s,h⟩ : ∃ s, D.S r ≠ D.S s := by
        by_cases e : D.S r = D.S 0
        · exact ⟨1,fun f => ne (e.symm.trans f)⟩
        exact ⟨0,e⟩
      exact (diff r s h).trans (Nat.add_le_add_right (card_filter_le _ _) 1)
    exact Linear.digit (L:=1) (by omega) (overlap hp ho) D.S ha hc D.V D.G D.R D.d
      (fun i hi => ⟨D.contains _,(D.mem i).mp hi⟩) diff rows D.tilted
  have pair (i j) (hi : i ∈ D.V) (hj : j ∈ D.V) (ij : D.R i ≠ D.R j) :
      D.d i = D.d j := by
    have different : D.S (D.R i) ≠ D.S (D.R j) :=
      fun e => D.private_point hi ij (by rw [← e];exact D.contains i)
    have many : 2 ≤ (D.S (D.R i) ∩ D.S (D.R j)).card := by
      rcases (show ∀ x y : Bit, x ≠ y → x=0 ∧ y=1 ∨ x=1 ∧ y=0 by decide)
        _ _ ij with ⟨a,b⟩|⟨a,b⟩
      · rw [a,b];omega
      rw [a,b,inter_comm];omega
    have together := two_common pr hr ho (ha _) (hc _) (ha _) (hc _) different many
    have same := together _ _ (D.middle ij) (D.middle ij.symm) _ (D.contains i)
      (D.private_point hi ij) _ (D.contains j) (D.private_point hj ij.symm)
    rw [D.shade_tag hi rfl,D.shade_tag hj rfl] at same
    exact Board.bit_inj _ _ same
  intro i hi j hj
  by_cases e : D.R i = D.R j
  · obtain ⟨r,ir⟩ := (show ∀ x : Bit, ∃ y, x ≠ y by decide) (D.R i)
    obtain ⟨l,hl⟩ := card_pos.mp ((by decide : 0 < 3).trans_le (D.large r))
    obtain ⟨vl,rl⟩ := mem_part.mp hl
    exact (pair i l hi vl (by rwa [rl])).trans (pair j l hj vl (by rwa [← e,rl])).symm
  exact pair i j hi hj e

#print axioms fixed_digit
end Torus.BinaryCases.Repeated.Rows
