import TorusFiveArborBraidFrame
namespace Torus.Pencil.Arbor.Depth.Braid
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

theorem Frame.equal_pair (G:Frame M δ N):
    δ 0=δ 1 ∨ δ 0=δ 2 ∨ δ 1=δ 2:=by
  by_contra! L
  obtain ⟨I,J,K⟩:=L
  have P₁:=G.pair (i:=0) K I.symm J.symm
  have P₂:=G.pair (i:=1) J I K.symm
  have P₃:=G.pair (i:=2) I J K
  obtain ⟨V,W,Z⟩:=G.three (i:=0) (l:=1) (h:=2) (by decide) (by decide) (by decide)
    K I.symm J.symm I.symm K.symm J
  obtain ⟨A₁,A₂,A₃⟩:=G.three (i:=0) (l:=1) (h:=2) (by decide) (by decide) (by decide)
    J.symm K.symm I J.symm I K
  have B:=G.odd
  omega

theorem Frame.fork (G:Frame M δ N):
    (∀j:F,δ j=δ 0) ∨ ∃i:F,δ (i+1)=δ (i-1) ∧ δ i≠δ (i+1):=by
  have E:∀a b c:F,let g:=BranchRay.triple a b c
      (g 0=g 1 ∨ g 0=g 2 ∨ g 1=g 2)→
        (∀j:F,g j=g 0) ∨ ∃i:F,g (i+1)=g (i-1) ∧ g i≠g (i+1):=by decide +kernel
  have R:=E (δ 0) (δ 1) (δ 2)
  rw [BranchRay.triple_eta] at R
  exact R G.equal_pair

theorem signs (i:F):i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1:=by revert i;decide

end Torus.Pencil.Arbor.Depth.Braid
