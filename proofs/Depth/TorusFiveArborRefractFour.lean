import TorusFiveArborRefractRow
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

theorem each4 (G:Charge 0 4 2 d f u z 1701):groupSize 3 5 f u≤95:=by
  by_contra! R
  have E:=G.cost (by norm_num only;omega)
  norm_num [Reserve.penalty] at E
  have X:=Torus.PrimeBudget.monotone (by decide:0<3) 5
    (show 95≤groupSize 3 5 f u-1 by omega)
  have J:Torus.PrimeBudget.cost 3 5 95>324:=by decide
  omega

theorem upper4 (G:∀u:F,Charge 0 4 2 d f u z 1701) (i u:F):
    groupSize 3 4 (f ∘ put i) u≤38 ∧ groupSize 3 5 f u+
      5*groupSize 3 4 (f ∘ put i) u+16*solidCount 3 (f ∘ put i) u≤270:=by
  obtain ⟨v,w,I,J,K⟩:=Rift.others u
  have D:=Wave.balance f 5
  rw [Braid.row _ I J K] at D
  have :=each4 (G v)
  have :=each4 (G w)
  have N:=each4 (G u)
  have P:53≤groupSize 3 5 f u:=by omega
  by_cases Y:0<groupSize 3 4 (f ∘ put i) u
  · obtain ⟨q,G₁,V⟩:=(G u).row (i:=i) Y
    norm_num only at V
    exact G₁.limit P N (by omega)
  have W:=Quota.triples 3 (f ∘ put i) u
  norm_num only at W
  constructor <;> omega

theorem all4 (G:∀u:F,Charge 0 4 2 d f u z 1701) (Z:Stats 4 f D)
    (u:F):0<D.win u:=by
  obtain ⟨v,w,O,Y,X⟩:=Rift.others u
  by_contra! R
  have P (i:F):D.win i≤47:=by
    have J:=Z.count i
    norm_num only at J
    have :=Z.stat.small i
    have :=each4 (G i)
    omega
  have Q:=Z.stat.mass
  rw [Braid.row _ O Y X] at Q
  have :=P v
  have :=P w
  have A:=Z.stat.few v w u X O.symm Y.symm (by omega) (by omega) (by omega)
  have :=Z.stat.full u
  have N:=Z.count u
  norm_num only at N
  have :=each4 (G v)
  have :=each4 (G w)
  have E:=Wave.balance f 5
  rw [Braid.row _ O Y X] at E
  omega

end Torus.Pencil.Arbor.Depth.Refract
