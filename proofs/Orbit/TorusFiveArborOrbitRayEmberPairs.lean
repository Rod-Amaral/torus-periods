import TorusFiveArborOrbitRayEmberInc
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

def weight (S:Finset (Spot q)) (p:Spot q):ℕ:=∑L∈lights p,(arc S L).card

theorem second_count (S:Finset (Spot q)):
    (∑p∈S,weight S p)=(∑L:Spot q,(arc S L).card^2):=by
  simp only [weight,lights,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro L _
  rw [←sum_filter,sum_const,smul_eq_mul,sq]
  rfl

theorem off (S:Finset (Spot q)) (p:Spot q):
    (∑L∈lights p,((arc S L).erase p).card)≤(S.filter (links p)).card:=by
  have E:(↑(lights p):Set (Spot q)).PairwiseDisjoint (fun L=>(arc S L).erase p):=by
    intro L A M B N
    apply disjoint_left.mpr
    intro r U V
    obtain ⟨D,H⟩:=mem_erase.mp U
    have I:=(mem_filter.mp A).2.2
    have J:=(mem_filter.mp B).2.2
    exact N ((I.equal (mem_filter.mp H).2.2 D.symm).symm.trans
      (J.equal (mem_filter.mp (mem_erase.mp V).2).2.2 D.symm))
  rw [←card_biUnion E]
  apply card_le_card
  intro r R
  obtain ⟨L,A,H⟩:=mem_biUnion.mp R
  obtain ⟨D,B⟩:=mem_erase.mp H
  obtain ⟨J,U,V⟩:=mem_filter.mp B
  exact mem_filter.mpr ⟨J,D.symm,L,U,(mem_filter.mp A).2.2,V⟩

theorem count_bound (S:Finset (Spot q)) (p:Spot q):
    weight S p≤(S.filter (links p)).card+q:=by
  have R (L):(arc S L).card≤((arc S L).erase p).card+1:=by
    by_cases M:p∈arc S L
    · rw [card_erase_of_mem M];omega
    rw [erase_eq_of_notMem M];omega
  apply (sum_le_sum (s:=lights p) (fun L _=>R L)).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,lights_size]
  apply Nat.add_le_add (off _ _)
  simpa only [ZMod.card] using card_le_univ (angles p)

theorem winning (Q:17≤q) (O:∀p∈S,outside p) (C:0<S.card):
    ∃p∈S,S.card≤8*((S.filter (links p)).card+q):=by
  obtain ⟨p,I,M⟩:=exists_max_image S (weight S) (card_pos.mp C)
  refine ⟨p,I,le_trans ?_ (Nat.mul_le_mul_left 8 (count_bound S p))⟩
  apply Nat.le_of_mul_le_mul_left _ C
  have L:=second_moment Q O
  rw [←second_count] at L
  rw [←sq,mul_left_comm S.card]
  apply L.trans
  apply Nat.mul_le_mul_left
  rw [←smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ M

end
end Torus.Duplex.Dusk
