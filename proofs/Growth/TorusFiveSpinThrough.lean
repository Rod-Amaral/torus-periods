import TorusFiveSpinMajority
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Polynomial
variable {D:Curve p}

theorem tangents (A:F) (v:F) :
    (univ.filter (fun t:F=>(t-v)^2=A)).card≤2 := by
  by_cases ne:(univ.filter (fun t:F=>(t-v)^2=A)).Nonempty
  · obtain ⟨x,hx⟩:=ne
    have incl:univ.filter (fun t:F=>(t-v)^2=A)⊆{x,2*v-x}:=by
      intro t ht
      have e:=(mem_filter.mp ht).2.trans (mem_filter.mp hx).2.symm
      have z:(t-x)*(t-(2*v-x))=0:=by linear_combination e
      simp only [mem_insert,mem_singleton]
      exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp
    exact (card_le_card incl).trans card_le_two
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem through (hp:6<p) (big:3*p<4*S.card) (ne:delta D z≠0) :
    ∃t∈S,∃x∈S,t≠x ∧ hit D t x z := by
  have n:=flip_inj ne
  let V:=S.image (flip D z)
  have size:V.card=S.card:=card_image_of_injective _ n
  have lo : 3<(V∩S).card:=by
    have high:=card_le_univ (V∪S)
    rw [ZMod.card] at high
    have := card_union_add_card_inter V S
    omega
  by_contra! h
  have sub:V∩S⊆insert z (univ.filter (fun t:F=>(t-z)^2=delta D z)):=by
    intro t ht
    obtain ⟨i,u⟩:=mem_inter.mp ht
    obtain ⟨x,hx,rfl⟩:=mem_image.mp i
    rw [mem_insert]
    by_cases eq:flip D z x=z
    · exact Or.inl eq
    have neq:x≠z:=by intro e;apply eq;simp [e,flip]
    have w:x=flip D z x:=by
      by_contra bad
      exact h x hx (flip D z x) u bad (line_transfer D neq)
    right
    rw [←w]
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [flip] at w
    have := sub_ne_zero.mpr neq
    field_simp at w
    linear_combination w
  have b:=(card_le_card sub).trans (card_insert_le _ _)
  have :=tangents (delta D z) z
  omega

#print axioms through
end
end Torus.Mirror.Spin
