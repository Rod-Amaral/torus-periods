import TorusFiveArborOrbitRayEmberBan
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

theorem openPair.improve (B:openPair S p) (O:outside p):improve S p:=by
  intro v V r R s T E
  exact B _ R _ T (mem_union_right _ (mem_biUnion.mpr ⟨v,V,forbidden O E⟩))

theorem openPair.fresh (B:openPair S p) (O:outside p) (R:r∈S) (T:s∈S):
    ¬sees p r.1 s.1:=by
  intro E
  exact B _ R _ T (mem_union_left _ (mem_union_left _ (forbidden O (E.send O))))

theorem openPair.prior (B:openPair S p) (O:outside p) (R:r∈S) (T:s∈S):
    act (turn r) (some s.1)≠some p.1:=by
  intro E
  have H:act (turn p) none=act (turn r) (some s.1):=by rw [turn,Ridge.Mist.ray_top O,E]
  exact B _ R _ T (mem_union_left _ (mem_union_right _ (forbidden O H)))

theorem openPair.order (B:openPair S p) (U:∀p∈S,outside p) (O:outside p) (R:r∈S) (T:s∈S):
    turn p*(turn r*turn s)≠1:=by
  intro L
  have H:=congrArg (fun f:G q=>act f none) L
  change act (turn p) (act (turn r) (act (turn s) none))=none at H
  rw [show act (turn s) none=some s.1 from Ridge.Mist.ray_top (U s T)] at H
  exact B.prior O R T (inj (turn p) (H.trans (Ridge.Mist.ray_pole O).symm))

theorem openPair.ordered (B:openPair S p) (U:∀p∈S,outside p) (O:outside p) (L:orderly S):
    orderly (insert p S):=by
  intro a A b W c C D E J H
  rcases mem_insert.mp A with rfl|A'
  · exact B.order U O ((mem_insert.mp W).resolve_left D.symm) ((mem_insert.mp C).resolve_left E.symm) H
  rcases mem_insert.mp W with rfl|W'
  · apply B.order U O ((mem_insert.mp C).resolve_left J.symm) A'
    rw [←mul_assoc]
    exact mul_eq_one_comm.mp H
  rcases mem_insert.mp C with rfl|C'
  · apply B.order U O A' W'
    rw [←mul_assoc] at H
    exact mul_eq_one_comm.mp H
  exact L _ A' _ W' _ C' D E J H

end
end Torus.Duplex.Dusk
