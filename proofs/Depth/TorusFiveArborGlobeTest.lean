import TorusFiveArborGlobeClassify
namespace Torus.Pencil.Arbor.Depth.Globe
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}

def peak3 (f:F→ℕ):ℕ:= max (f 0) (max (f 1) (f 2))
def peakBeam (M:Map') (r:F):ℕ:=
  peak3 fun i=>peak3 fun u=>if points (M i u)=0 then 0 else beam (loadMap M) i u r

def rule (M:Map') (high:Bool) : Prop :=
  let p:=peakBeam M 1
  let q:=peakBeam M 2
  p≤9 ∧ q≤9 ∧ ∀i u:F,
    (if high then M i u=112 else 5≤points (M i u)) →
    0<beam (loadMap M) i u 1 → 0<beam (loadMap M) i u 2 →
    let a:=beam (loadMap M) i u 0
    a+p+q≤18 ∨ (high=false ∧ a≤6 ∧ a+p+q≤21)
instance (M:Map') (high:Bool):Decidable (rule M high):=by unfold rule;dsimp;infer_instance

def grid (a b c:Fin 24) : Map' := fun i=>if i=0 then saved a else if i=1 then saved b else saved c
def minor (a:Fin 12) : Fin 24 := ⟨a.val,by omega⟩
def finalSix (a:Fin 6) : Fin 24 := ⟨a.val+18,by omega⟩

set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 5000

theorem terminal_grid : ∀a b c:Fin 6,¬rule (grid (finalSix a) (finalSix b) (finalSix c)) true:=by
  decide +kernel

theorem small_grid : ∀a b c:Fin 12,¬rule (grid (minor a) (minor b) (minor c)) false:=by
  decide +kernel

end Torus.Pencil.Arbor.Depth.Globe
