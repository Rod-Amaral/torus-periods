import TorusFiveWaveSecond
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

noncomputable def debt (p:ℕ) [Fact p.Prime] (f:I→Point) (u:Q) :=
  ∑ i ∈ stripe f u, copies p f i

theorem total_debt (p:ℕ) [Fact p.Prime] (f:I→Point) :
    ∑ u:Q, debt p f u = ∑ i, copies p f i := by
  exact sum_fiberwise _ (fun i => low q (f i)) _

theorem total_rows (f:I→Point) :
    ∑ u:Q, (stripe f u).card = Fintype.card I := by
  unfold stripe
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun i => low q (f i))]
  simp

theorem Board.second_rows (h:Board q p f) (b:Test q p) :
    ∑ L:Option P × P, ∑ u:Q, (ray f (stripe f u) L).card^2 ≤
      4*q*(q*(p+1)) + p*(8*q^2) := by
  have cmp (u:Q) : ∑ L:Option P × P, (ray f (stripe f u) L).card^2 ≤
      4*q*(stripe f u).card + p*debt p f u :=
    (second p _ f).trans (Nat.add_le_add_right
      (by rw [sq];exact Nat.mul_le_mul_right _ (h.strip_bound b u)) _)
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) (fun u _ => cmp u)).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum,total_debt,total_rows,h.size]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (h.energy b)) _

noncomputable def solo (p:ℕ) [Fact p.Prime] (f:I→Point) (u:Q) :=
  univ.filter (fun L:Option (ZMod p) × ZMod p => (ray f univ L).Nonempty ∧ ray f univ L ⊆ stripe f u)

omit [Fact q.Prime] in
theorem solo_point {u:Q} {L:Option P × P} (d:L∈solo p f u) :
    ray f (stripe f u) L = ray f univ L := by
  refine Subset.antisymm (filter_subset_filter _ (subset_univ _)) ?_
  exact fun _ a => mem_filter.mpr ⟨(mem_filter.mp d).2.2 a,(mem_filter.mp a).2⟩

theorem solo_unique {L:Option P × P} :
    (univ.filter fun u:Q => L∈solo p f u).card≤1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨ne,a⟩ := (mem_filter.mp (mem_filter.mp hu).2).2
  obtain ⟨i,hi⟩ := ne
  exact (mem_filter.mp (a hi)).2.symm.trans (mem_filter.mp
    ((mem_filter.mp (mem_filter.mp hv).2).2.2 hi)).2

#print axioms Board.second_rows
end Torus.Bridge
