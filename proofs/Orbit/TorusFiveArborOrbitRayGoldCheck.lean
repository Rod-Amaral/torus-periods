import TorusFiveArborOrbitRayGoldTables
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem unit_norm:∀j:J,(pose j).norm=⟨4,0⟩:=by decide +kernel

theorem traces:∀j:J,j≠0 → (pose j).a=⟨0,0⟩ ∨ (pose j).a=⟨1,0⟩ ∨
    (pose j).a=⟨0,1⟩ ∨ (pose j).a=⟨-1,1⟩:=by decide +kernel

theorem generator_ne:∀i:I,generator i≠0:=by decide +kernel

theorem planes:∀i j k:I,i≠j → i≠k → j≠k →
    let d:=Q.det (axis i) (axis j) (axis k)
    d=⟨4,0⟩ ∨ d=⟨-4,0⟩ ∨ d=⟨0,4⟩ ∨ d=⟨0,-4⟩ ∨ d=⟨-4,4⟩ ∨ d=⟨4,-4⟩:=by
  decide +kernel

theorem steps:∀i:I,∀j:J,
    (axis i).times (pose j)=(pose (step i j)).scale ⟨2,0⟩ ∨
    (axis i).times (pose j)=(pose (step i j)).scale ⟨-2,0⟩:=by
  decide +kernel

end Torus.Duplex.Gold
