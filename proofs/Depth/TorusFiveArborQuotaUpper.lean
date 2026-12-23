import TorusFiveArborQuotaTight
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

theorem Bill.minimal (G:Bill d 4 f u z p) (J:0<solidCount 4 f u):
    240+groupSize 3 5 f u≤p:=by
  obtain ⟨i,X⟩:=contains J
  have K:=triples 3 (f ∘ put i) u
  norm_num only at K
  obtain ⟨q,G₁,V⟩:=G.row (i:=i) (by norm_num only;omega)
  have :=(G₁.inside X).2
  norm_num only at V
  omega

theorem Bill.first_row (G:Bill d 4 f u z p) (J:0<solidCount 4 f u)
    (Q:p≤316+groupSize 3 5 f u):
    6*groupSize 3 5 f u+16*solidCount 4 f u+405≤3*p:=by
  have L:=G.minimal J
  have D (i:F):3*groupSize 3 4 (f ∘ put i) u+16*solidCount 3 (f ∘ put i) u+135≤
      p-groupSize 3 5 f u:=by
    by_cases M:0<groupSize 3 4 (f ∘ put i) u
    · obtain ⟨q,G₁,V⟩:=G.row (i:=i) M
      norm_num only at V
      exact G₁.narrow (by omega) (by omega) (by omega)
    have :=triples 3 (f ∘ put i) u
    norm_num only at this
    omega
  have X:=D 0
  have Y:=D 1
  have Z:=D 2
  have V:=Duet.sizes (m:=4) f u
  rw [Wing.sum3 _ 0,zero_add,show (0:F)-1=2 by decide] at V
  norm_num only at V
  rw [tree_sum f u 3]
  omega

end Torus.Pencil.Arbor.Depth.Quota
