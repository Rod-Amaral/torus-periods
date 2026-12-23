import TorusFiveStripCover
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}

omit [Fintype I] in
theorem incidence {L : Finset (P × P)} (h : L ⊆ sparse p f V) :
    2*L.card*p ≤
    2*(L.biUnion fun l => graphLine l ∩ holes p f V).card + L.card*(L.card+3) := by
  let U (l : P × P) := graphLine l ∩ holes p f V
  change _ ≤ 2*(L.biUnion U).card + _
  induction L using Finset.induction_on with
  | empty => simp
  | @insert a s an ih =>
    have prev := ih ((subset_insert _ _).trans h)
    have one : p≤ (U a).card+2 := missed (h (mem_insert_self _ _))
    have cover : (U a ∩ s.biUnion U).card ≤ s.card := by
      rw [inter_biUnion]
      have le : ∑ b∈s, (U a ∩ U b).card ≤ ∑ _b∈s, 1 := by
        apply sum_le_sum
        intro b hb
        have sub : U a ∩ U b ⊆ graphLine a ∩ graphLine b := by
          intro v hv
          obtain ⟨av,bv⟩ := mem_inter.mp hv
          exact mem_inter.mpr ⟨(mem_inter.mp av).1,(mem_inter.mp bv).1⟩
        exact (card_le_card sub).trans (cross_le (fun e => an (e.symm ▸ hb)))
      rw [sum_const,smul_eq_mul,mul_one] at le
      exact card_biUnion_le.trans le
    have e := card_union_add_card_inter (U a) (s.biUnion U)
    rw [biUnion_insert,card_insert_of_notMem an]
    nlinarith

omit [Fintype I] in
theorem missing_bound {k : ℕ} (h : k≤(sparse p f V).card) :
    2*k*p ≤ 2*(holes p f V).card+k*(k+3) := by
  obtain ⟨L,sub,c⟩ := exists_subset_card_eq h
  have b := incidence sub
  rw [c] at b
  have le : (L.biUnion fun l => graphLine l ∩ holes p f V).card ≤ (holes p f V).card :=
    card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  omega

#print axioms missing_bound
end Torus.Strips
