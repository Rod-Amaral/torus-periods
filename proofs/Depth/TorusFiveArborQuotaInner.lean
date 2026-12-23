import TorusFiveArborQuotaCount
namespace Torus.Pencil.Arbor.Depth.Quota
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
open Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Reserve

theorem Bill.twenty (G:Bill d 2 f u z p) (J:0<solidCount 2 f u):
    groupSize 3 3 f u+24≤p:=by
  obtain ⟨i,X⟩:=contains J
  have K:=triples 1 (f ∘ put i) u
  norm_num only at K
  obtain ⟨q,G₁,V⟩:=G.row (i:=i) (by norm_num only;omega)
  have :=G₁.nine X
  norm_num only at V
  omega

theorem Bill.solid_row (G:Bill d 3 f u z p)
    (J:0<solidCount 2 (f ∘ put i) u):
    groupSize 3 4 f u+2*groupSize 3 3 (f ∘ put i) u+72≤p ∧
    groupSize 3 4 f u+6*solidCount 2 (f ∘ put i) u+72≤p:=by
  have K:=triples 2 (f ∘ put i) u
  norm_num only at K
  obtain ⟨q,G₁,V⟩:=G.row (i:=i) (by norm_num only;omega)
  have :=G₁.twenty J
  norm_num only at V
  constructor <;> omega

theorem Bill.inside (G:Bill d 3 f u z p) (J:0<solidCount 3 f u):
    groupSize 3 4 f u+78≤p ∧ 240+groupSize 3 4 f u≤3*p:=by
  obtain ⟨i,X⟩:=contains J
  obtain ⟨_,Y⟩:=G.solid_row X
  have :=triples 3 f u
  norm_num only at this
  constructor <;> omega

theorem Bill.uniform (G:Bill d 3 f u z p) (J:∀i:F,0<solidCount 2 (f ∘ put i) u):
    5*groupSize 3 4 f u+216≤3*p:=by
  have H (i:F):= (G.solid_row (J i)).1
  have X:=H 0
  have Y:=H 1
  have Z:=H 2
  have V:=Duet.sizes (m:=3) f u
  rw [Wing.sum3 _ 0,zero_add,show (0:F)-1=2 by decide] at V
  norm_num only at V
  omega

end Torus.Pencil.Arbor.Depth.Quota
