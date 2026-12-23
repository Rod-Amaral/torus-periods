import TorusFiveArborGapAnchor
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S:Finset (XY p)} {V:Finset I}

theorem Grid.common (h:Grid q p k d f) (wide:Wide q p d)
    (large:7≤p) (few:d<2*q) :
    ∃ T:Finset (XY p), p+1≤T.card+d ∧ ∀ c:Q, T⊆scene p f c := by
  obtain ⟨W,A,B⟩:=h.anchor large few wide
  let bad (c:Q) := W \ scene p f c
  let U := univ.biUnion bad
  have a (c:Q) (_:c∈univ) : (bad c).card+(part univ (base q f) c).card = W.card := by
    change (bad c).card+(stripe f c).card=_
    rw [←(h.rows c).2.1]
    exact card_sdiff_add_card_eq_card (B c)
  have e := sum_congr rfl a
  rw [sum_add_distrib,total,card_univ,sum_const,card_univ,ZMod.card,smul_eq_mul] at e
  have b : U.card≤∑ c,(bad c).card := card_biUnion_le
  have g : W.card≤(W \ U).card+U.card := by
    have := card_sdiff_add_card_inter W U
    have := card_le_card (inter_subset_right (s₁:=W) (s₂:=U))
    omega
  have := h.size
  have Y:=Nat.mul_le_mul_left (q-1) A.hi
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at Y
  have:=Nat.le_mul_of_pos_left W.card (Tree.prime q).pos
  have:=Nat.le_mul_of_pos_left (p+1) (Tree.prime q).pos
  refine ⟨W \ U,by omega,?_⟩
  intro c z hz
  obtain ⟨hw,n⟩ := mem_sdiff.mp hz
  exact Classical.byContradiction fun no => n (mem_biUnion.mpr
    ⟨c,mem_univ _,mem_sdiff.mpr ⟨hw,no⟩⟩)


open Ovals
theorem Grid.common_labels (h:Grid q p k d f) (wide:Wide q p d)
    (large:7≤p) (few:d<2*q) : Labels q (q^k) (p+1-d) := by
  obtain ⟨T,L,hs⟩ := h.common wide large few
  apply Labels.mono (t:=T.card) _ (by omega)
  apply all_common (Tree.prime p) h.co f h.cap T rfl
  intro z hz i
  obtain ⟨l,hl,e⟩ := mem_image.mp (hs (i.val:Q) hz)
  refine ⟨l,?_,e⟩
  rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast]
  exact (mem_part.mp hl).2


#print axioms Grid.common_labels
end Torus.Near
