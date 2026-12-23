import TorusFiveArborOrbitRayEmberCost
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

theorem Bank.injective (L:Bank S):Set.InjOn Prod.fst (↑S:Set (Spot q)):=by
  intro r R s T E
  by_contra D
  exact (L.joins _ R _ T D).ne E

theorem Fresh.new (Y:Fresh S p):p∉S:=fun H=>(Y.joins _ H).1 rfl

theorem Bank.more (L:Bank S) (Y:Fresh S p):Bank (insert p S):=by
  have B:=accessible Y.spare
  refine ⟨?_,?_,?_,B.ordered L.out Y.out L.paths,preserve L.out L.paths L.sparse Y.out
    (B.improve Y.out),B.apart' L.out Y.out L.owns⟩
  · intro r R
    rcases mem_insert.mp R with rfl|R'
    · exact Y.out
    exact L.out _ R'
  · intro r R s T D
    rcases mem_insert.mp R with rfl|R' <;> rcases mem_insert.mp T with rfl|T'
    · exact (D rfl).elim
    · exact Y.joins _ T'
    · exact (Y.joins _ R').flip
    exact L.joins _ R' _ T' D
  intro a A b W c C D E J H
  have R (u v) (I:u∈S) (K:v∈S) (N:u≠v):¬row u v p:=
    misses Y.spare I K (L.joins _ I _ K N).ne
  rcases mem_insert.mp A with rfl|A'
  · exact R _ _ ((mem_insert.mp W).resolve_left D.symm) ((mem_insert.mp C).resolve_left E.symm)
      J H.rotate
  rcases mem_insert.mp W with rfl|W'
  · exact R _ _ ((mem_insert.mp C).resolve_left J.symm) A' E.symm H.rotate.rotate
  rcases mem_insert.mp C with rfl|C'
  · exact R _ _ A' W' D H
  exact L.cap _ A' _ W' _ C' D E J H

theorem empty_bank (q:ℕ) [Fact q.Prime]:Bank (∅:Finset (Spot q)):=by
  constructor
  · simp
  · simp
  · simp
  · simp [orderly]
  · intro v _ U I H
    obtain ⟨x,X⟩:=card_pos.mp (show 0<U.card by omega)
    have J:=(neighbors.mp (I X)).2
    simp [graph] at J
  simp [apart]

theorem empty_fresh (H:outside p):Fresh ∅ p:=by
  exact ⟨H,by simp,by simp [banned]⟩

end
end Torus.Duplex.Dusk
