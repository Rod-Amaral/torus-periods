import TorusFiveNearAgree
namespace Torus.Near
open Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S:Finset (XY p)} {V:Finset I}

theorem Grid.kept (h:Grid q p k d f) (wide:Wide q p d)
    {x:Q} (full:(scene p f x).card=p+1) :
    ∃ T:Finset (XY p), p+1≤T.card+d ∧ ∀ c:Q, T⊆scene p f c := by
  let W := scene p f x
  let bad (c:Q) := W \ scene p f c
  let U := univ.biUnion bad
  have a (c:Q) (_:c∈univ) : (bad c).card+(part univ (base q f) c).card = p+1 := by
    change (bad c).card+(stripe f c).card=_
    rw [←(h.rows c).2.1,←full]
    exact card_sdiff_add_card_eq_card (h.agree wide full c)
  have e := sum_congr rfl a
  rw [sum_add_distrib,total,card_univ,sum_const,card_univ,ZMod.card,smul_eq_mul] at e
  have b : U.card≤∑ c,(bad c).card := card_biUnion_le
  have g : W.card≤(W \ U).card+U.card := by
    have := card_sdiff_add_card_inter W U
    have := card_le_card (inter_subset_right (s₁:=W) (s₂:=U))
    omega
  have := h.size
  change W.card=p+1 at full
  refine ⟨W \ U,by omega,?_⟩
  intro c z hz
  obtain ⟨hw,n⟩ := mem_sdiff.mp hz
  exact Classical.byContradiction fun no => n (mem_biUnion.mpr
    ⟨c,mem_univ _,mem_sdiff.mpr ⟨hw,no⟩⟩)

#print axioms Grid.kept
end Torus.Near
