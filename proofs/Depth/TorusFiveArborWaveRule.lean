import TorusFiveArborWaveSharp
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}

def possible (M:Map') : Prop :=
  let p:=peakBeam M 1
  let q:=peakBeam M 2
  p≤9 ∧ q≤9 ∧ ∀i u:F,5≤points (M i u) →
    0<beam (loadMap M) i u 1 → 0<beam (loadMap M) i u 2 →
    beam (loadMap M) i u 0+p+q≤21
instance (M:Map'):Decidable (possible M):=by unfold possible;dsimp;infer_instance

def quantity (M:Map') (u:F):ℕ:=points (M 0 u)+points (M 1 u)+points (M 2 u)
def options (M:Map'):Prop:=
  5≤peakBeam M 1 ∧ 5≤peakBeam M 2 ∧
  (∀u:F,quantity M u=0 ∨ (12≤quantity M u ∧ quantity M u≤15)) ∧
  (∃i u:F,5≤points (M i u) ∧ 0<beam (loadMap M) i u 1 ∧ 0<beam (loadMap M) i u 2 ∧
      14≤beam (loadMap M) i u 0+peakBeam M 1 ∧ 14≤beam (loadMap M) i u 0+peakBeam M 2 ∧
      8≤beam (loadMap M) i u 0)
instance (M:Map'):Decidable (options M):=by unfold options;infer_instance

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 5000
theorem table : ∀a b c:Fin 12,
    possible (grid (minor a) (minor b) (minor c))→ options (grid (minor a) (minor b) (minor c)):=by
  decide +kernel

end Torus.Pencil.Arbor.Depth.Wave
