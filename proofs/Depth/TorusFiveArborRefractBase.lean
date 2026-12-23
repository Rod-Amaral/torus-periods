import TorusFiveArborRefractCharge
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

theorem Charge.solid (G:Charge k 0 b d f u z p) (J:0<solidCount 0 f u):Solid 3 (k+2) f u:=by
  rw [solidCount] at J
  split at J
  · rename_i S
    intro x X
    obtain ⟨i,y,Y,rfl⟩:=breakdown X
    rw [←S (put i 0) (put_lt i (by decide:0<3^0))]
    apply (G.tint.diff (put_lt i Y) (put_lt i (Nat.pow_pos (by decide:0<3)))).mpr
    rw [dy G.good.lip,pow_one]
    exact dvd_mul_right _ _
  omega

theorem Charge.nine (G:Charge 0 0 b d f u z p) (J:0<solidCount 0 f u):17≤p:=by
  obtain ⟨x,X,U,K⟩:=Reserve.start (k:=1) (b:=b) G.good G.gain (G.solid J)
  have :=G.room x X U
  norm_num [Reserve.penalty] at K
  norm_num only at this
  omega

theorem Charge.line (G:Charge 0 1 b d f u z p) (J:0<solidCount 1 f u):
    3*groupSize 3 2 f u+42≤p:=by
  obtain ⟨i,X⟩:=Quota.contains J
  have K:=Quota.triples 0 (f ∘ put i) u
  have E:groupSize 3 1 (f ∘ put i) u≤3:=group_le
  norm_num only at K
  obtain ⟨q,G₁,V⟩:=G.row (i:=i) (by norm_num only;omega)
  have :=G₁.nine X
  norm_num only at V
  omega

theorem Charge.middle (G:Charge 0 2 b d f u z p) (J:0<solidCount 2 f u):
    3*groupSize 3 3 f u+144≤p:=by
  obtain ⟨i,X⟩:=Quota.contains J
  have K:=Quota.triples 1 (f ∘ put i) u
  norm_num only at K
  obtain ⟨q,G₁,V⟩:=G.row (i:=i) (by norm_num only;omega)
  have :=G₁.line X
  norm_num only at V
  omega

end Torus.Pencil.Arbor.Depth.Refract
