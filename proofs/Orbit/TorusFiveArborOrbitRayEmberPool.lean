import TorusFiveArborOrbitRayEmberPairs
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

variable {W:Finset (Spot q)}

def room (h q:ℕ):ℕ:=(cost h+1)*q

theorem loss {α:Type} [DecidableEq α] (A B:Finset α):A.card≤(A \ B).card+B.card:=by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x I
  by_cases X:x∈B
  · exact mem_union_right _ X
  exact mem_union_left _ (mem_sdiff.mpr ⟨I,X⟩)

theorem initial (q h:ℕ) [Fact q.Prime]:
    ∃W:Finset (Spot q),(∀p∈W,Fresh ∅ p) ∧ q^2≤W.card+2*room h q:=by
  let T:=(univ:Finset (ZMod q)).image (fun x=>(x,x^2))
  refine ⟨univ \ T,?_,?_⟩
  · intro p P
    apply empty_fresh
    intro E
    exact (mem_sdiff.mp P).2 (mem_image.mpr ⟨p.1,mem_univ _,Prod.ext rfl E⟩)
  have L:=loss univ T
  rw [total_lines] at L
  have E:T.card≤q:=image_size _
  unfold room
  rw [add_mul,one_mul]
  omega

theorem replenish (Q:17≤q) (L:Bank S) (B:S.card<h)
    (F₀:∀p∈W,Fresh S p) (P:0<W.card):
    ∃T U:Finset (Spot q),Bank T ∧ T.card=S.card+1 ∧ (∀p∈U,Fresh T p) ∧
      W.card≤8*(U.card+room h q):=by
  obtain ⟨p,I,M⟩:=winning Q (fun x X=>(F₀ x X).out) P
  let T:=insert p S
  have K:T.card=S.card+1:=card_insert_of_notMem (F₀ _ I).new
  refine ⟨T,W.filter (links p) \ banned T,L.more (F₀ _ I),K,?_,?_⟩
  · intro r R
    obtain ⟨H,C⟩:=mem_sdiff.mp R
    obtain ⟨J,D⟩:=mem_filter.mp H
    refine ⟨(F₀ r J).out,?_,C⟩
    intro s A
    rcases mem_insert.mp A with rfl|A'
    · exact D.flip
    exact (F₀ r J).joins _ A'
  apply M.trans
  apply Nat.mul_le_mul_left
  have R:=(banned_size T).trans (Nat.mul_le_mul_right q (cost_mono (show T.card≤h by omega)))
  have V:=loss (W.filter (links p)) (banned T)
  unfold room
  rw [add_mul,one_mul]
  omega

end
end Torus.Duplex.Dusk
