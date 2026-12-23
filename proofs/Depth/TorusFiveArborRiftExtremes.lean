import TorusFiveArborRiftGroup
namespace Torus.Pencil.Arbor.Depth.Rift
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
open Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Quota
variable {B₁:Board}

theorem row_values (H:Feasible 3 6 (6+(1+d+1)) z) (G:∀u:F,Gain 6 d z f u)
    (P:Stats 4 (f ∘ put i) D) (u:F):
    D.win u≤59 ∧ solidCount 4 (f ∘ put i) u≤21:=by
  obtain ⟨v,w,O,Y,X⟩:=others u
  obtain ⟨V,E⟩:=Quota.upper H G i u
  have K:=P.count u
  norm_num only at K
  have:=P.stat.small u
  have:=P.stat.full u
  have:=Quota.each H (G v)
  have:=Quota.each H (G w)
  have J:=Wave.balance f 6
  rw [Braid.row _ O Y X] at J
  constructor <;> omega

theorem row_total (H:Feasible 3 6 (6+(1+d+1)) z) (G:∀u:F,Gain 6 d z f u)
    (i:F):(make L f).tot i≤30:=by
  have A:=(Quota.upper H G i 0).2
  have B:=(Quota.upper H G i 1).2
  have C:=(Quota.upper H G i 2).2
  have D:=Wave.balance f 6
  have E:=Wave.balance (f ∘ put i) 5
  change (∑u:F,solidCount 4 (f ∘ put i) u)≤30
  rw [Braid.row _ (by decide:(0:F)≠1) (by decide:(0:F)≠2) (by decide:(1:F)≠2)] at D E ⊢
  omega

theorem vertical (H:Feasible 3 6 (6+(1+d+1)) z) (G:∀u:F,Gain 6 d z f u)
    (P:∀i:F,Stats 4 (f ∘ put i) (L i)) (u:F):
    (∑i:F,(make L f).weight i u)≤303:=by
  have Z (i:F):(make L f).weight i u=groupSize 3 5 (f ∘ put i) u+
      2*solidCount 4 (f ∘ put i) u:=by
    have :=(P i).count u
    norm_num only at this
    unfold Board.weight make
    simp only
    omega
  have A:=(Quota.upper H G 0 u).2
  have B:=(Quota.upper H G 1 u).2
  have C:=(Quota.upper H G 2 u).2
  have D:=Duet.sizes (m:=5) f u
  norm_num only at D
  rw [Braid.row _ (by decide:(0:F)≠1) (by decide:(0:F)≠2) (by decide:(1:F)≠2)] at D ⊢
  rw [Z,Z,Z]
  omega

end Torus.Pencil.Arbor.Depth.Rift
