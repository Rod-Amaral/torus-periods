import TorusFiveArborRefractGrid
namespace Torus.Pencil.Arbor.Depth.Refract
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
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Quorum
variable {L:F→Quorum.Poll} {D:Quorum.Poll} {c g₁ g₂:ℕ} {U V:Finset ℕ} {o₁ o₂:ℕ}
open Torus.Pencil.Arbor.Depth.Chord Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Rift
variable {a₀:ℕ}

theorem exclude4 (J:5≤d) (H:Feasible 3 6 (6+(2+d+1)) z) (T:Tint 3 6 4 z f)
    (G:∀u:F,Gain 6 d z f u):False:=by
  have E (i:F):∃D:Quorum.Poll,Stats 3 (f ∘ put i) D:=
    stats (k:=1) (H.restrict i) (T.down H.lip i)
      (fun u=>lower_gain ((G u).down i) (by omega))
  choose L P using E
  have A (u:F):Charge 0 4 2 d f u z 1701:=
    ⟨H,T,G u,fun _ X _=>Reserve.upper (b:=2) (D:=d) H rfl X⟩
  exact (grid4 A J P).absurd

theorem no4 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (G:∀u:F,Gain 6 5 z f u):False:=exclude4 (d:=5) (by decide) H T G

end Torus.Pencil.Arbor.Depth.Refract
