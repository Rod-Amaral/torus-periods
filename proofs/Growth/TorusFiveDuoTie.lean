import TorusFiveSpinTwice
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Polynomial
variable {D:Curve p}

theorem sparse (g:Closed D S T) (_ne:delta D z≠0) (out:z∉T) :
    ((S.image (flip D z))∩S).card≤3 := by
  let V:=S.image (flip D z)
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
      exact out (g.paired x hx _ u bad z (line_transfer D neq))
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
  exact b.trans (by omega)


theorem small (g:Closed D S T) (ne:delta D z≠0) (out:z∉T) :
    2*S.card≤p+3:=by
  let V:=S.image (flip D z)
  have size:V.card=S.card:=card_image_of_injective _ (flip_inj ne)
  have high:=card_le_univ (V∪S)
  rw [ZMod.card] at high
  have b:(V∩S).card≤3:=sparse g ne out
  have :=card_union_add_card_inter V S
  omega

theorem limit (g:Closed D V W) (dis:Disjoint S V) (ne:delta D z≠0) (out:z∉W) :
    ((S.image (flip D z))∩S).card+2*V.card≤p+3:=by
  let A:=S.image (flip D z)∩S
  let B:=V.image (flip D z)
  have n:=flip_inj ne
  have size:B.card=V.card:=card_image_of_injective _ n
  have dj:Disjoint A (B∪V):=by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨u,t⟩:=mem_inter.mp hx
    rcases mem_union.mp h with i|i
    · obtain ⟨a,ha,rfl⟩:=mem_image.mp u
      obtain ⟨b,hb,e⟩:=mem_image.mp i
      exact disjoint_left.mp dis ha ((n e) ▸ hb)
    exact disjoint_left.mp dis t i
  have high:=card_le_univ (A∪(B∪V))
  rw [ZMod.card,card_union_of_disjoint dj] at high
  have b:(B∩V).card≤3:=sparse g ne out
  have :=card_union_add_card_inter B V
  change A.card+2*V.card≤p+3
  omega

#print axioms limit

end
end Torus.Mirror.Spin.Duo
