import TorusFiveArborOrbitRayEmberAccess
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

def apart (S:Finset (Spot q)):Prop:=∀r∈S,∀s∈S,¬(graph S).edge r.1 s.1

theorem openPair.apart' (B:openPair S p) (U:∀p∈S,outside p) (O:outside p) (L:apart S):
    apart (insert p S):=by
  have fresh (x y) (X:x∈insert p S) (Y:y∈insert p S):¬sees p x.1 y.1:=by
    intro E
    rcases mem_insert.mp X with rfl|X'
    · exact E.anchor O rfl
    rcases mem_insert.mp Y with rfl|Y'
    · exact E.flip.anchor O rfl
    exact B.fresh O X' Y' E
  intro r R s T E
  obtain ⟨v,V,M⟩:=(insert_edge.mp E).resolve_left (fresh _ _ R T)
  rcases mem_insert.mp R with rfl|R' <;> rcases mem_insert.mp T with rfl|T'
  · exact M.1 rfl
  · exact B.prior O V T' (M.flip.send (U _ V))
  · exact B.prior O V R' (M.send (U _ V))
  exact L _ R' _ T' ⟨v,V,M⟩

theorem apart.alone (B:apart S):Alone (graph S) (S.image Prod.fst):=by
  intro x X y Y
  obtain ⟨r,R,rfl⟩:=mem_image.mp X
  obtain ⟨s,T,rfl⟩:=mem_image.mp Y
  exact B _ R _ T

end
end Torus.Duplex.Dusk
