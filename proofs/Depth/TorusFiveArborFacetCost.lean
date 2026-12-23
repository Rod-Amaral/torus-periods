import TorusFiveArborFacetLoss
namespace Torus.Pencil.Arbor.Depth.Facet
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
open Torus.Pencil.Arbor.Depth.Refract Torus.Chain.Canopy.Jump Torus.Chain.Divide Torus.RowGraph
variable {B₁:Rift.Board}

theorem each3 (G:Charge 1 3 3 d f u z 2187):groupSize 3 4 f u≤33:=by
  by_contra! R
  have E:=G.cost (by norm_num only;omega)
  norm_num [Reserve.penalty] at E
  have X:=Torus.PrimeBudget.monotone (by decide:0<3) 4
    (show 33≤groupSize 3 4 f u-1 by omega)
  have J:Torus.PrimeBudget.cost 3 4 33>90:=by decide
  omega

theorem sub_row (G:Charge 1 1 3 d f u z p) (J:0<solidCount 1 f u):
    9*groupSize 3 2 f u+192≤p:=by
  obtain ⟨i,X⟩:=Quota.contains J
  have K:=Quota.triples 0 (f ∘ put i) u
  have E:groupSize 3 1 (f ∘ put i) u≤3:=group_le
  norm_num only at K
  obtain ⟨q,G₁,V⟩:=G.row (i:=i) (by norm_num only;omega)
  have :=floor27 G₁ X
  norm_num only at V
  omega

theorem main_row (G:Charge 1 2 3 d f u z p) (J:0<solidCount 2 f u):
    9*groupSize 3 3 f u+630≤p:=by
  obtain ⟨i,X⟩:=Quota.contains J
  have K:=Quota.triples 1 (f ∘ put i) u
  norm_num only at K
  obtain ⟨q,G₁,V⟩:=G.row (i:=i) (by norm_num only;omega)
  have :=sub_row G₁ X
  norm_num only at V
  omega

theorem upper3 (G:∀u:F,Charge 1 3 3 d f u z 2187) (i u:F):
    groupSize 3 3 (f ∘ put i) u≤15 ∧ groupSize 3 4 f u+
      6*solidCount 2 (f ∘ put i) u≤33:=by
  obtain ⟨v,w,I,J,K⟩:=Rift.others u
  have D:=Wave.balance f 4
  rw [Braid.row _ I J K] at D
  have :=each3 (G v)
  have :=each3 (G w)
  have N:=each3 (G u)
  have P:15≤groupSize 3 4 f u:=by omega
  have W:=Quota.triples 2 (f ∘ put i) u
  norm_num only at W
  by_cases Y:0<groupSize 3 3 (f ∘ put i) u
  · obtain ⟨q,G₁,V⟩:=(G u).row (i:=i) Y
    norm_num only at V
    constructor
    · by_contra! R
      have A:=G₁.cost Y
      norm_num [Reserve.penalty] at A
      have B:=Torus.PrimeBudget.monotone (by decide:0<3) 3
        (show 15≤groupSize 3 3 (f ∘ put i) u-1 by omega)
      have C:Torus.PrimeBudget.cost 3 3 15>30:=by decide
      omega
    by_cases U:0<solidCount 2 (f ∘ put i) u
    · have :=main_row G₁ U
      omega
    omega
  constructor <;> omega

end Torus.Pencil.Arbor.Depth.Facet
