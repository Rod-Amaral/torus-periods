import TorusFiveArborRefractFour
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

noncomputable def small_board (L:F→Quorum.Poll) (f:ℕ→F):Rift.Board:=
  ⟨fun i=>(L i).win,fun i=>(L i).seen,fun i=>solidCount 3 (f ∘ put i)⟩

theorem cells (G:∀u:F,Charge 0 4 2 d f u z 1701)
    (P:Stats 3 (f ∘ put i) D) (u:F):
    D.win u≤19 ∧ solidCount 3 (f ∘ put i) u≤7:=by
  obtain ⟨v,w,O,Y,X⟩:=others u
  obtain ⟨V,E⟩:=upper4 G i u
  have K:=P.count u
  norm_num only at K
  have:=P.stat.small u
  have:=P.stat.full u
  have:=each4 (G v)
  have:=each4 (G w)
  have J:=Wave.balance f 5
  rw [Braid.row _ O Y X] at J
  constructor <;> omega

theorem horiz (G:∀u:F,Charge 0 4 2 d f u z 1701)
    (i:F):(small_board L f).tot i≤10:=by
  have A:=(upper4 G i 0).2
  have B:=(upper4 G i 1).2
  have C:=(upper4 G i 2).2
  have D:=Wave.balance f 5
  have E:=Wave.balance (f ∘ put i) 4
  change (∑u:F,solidCount 3 (f ∘ put i) u)≤10
  rw [Braid.row _ (by decide:(0:F)≠1) (by decide:(0:F)≠2) (by decide:(1:F)≠2)] at D E ⊢
  omega

theorem vert (G:∀u:F,Charge 0 4 2 d f u z 1701)
    (P:∀i:F,Stats 3 (f ∘ put i) (L i)) (u:F):
    (∑i:F,(small_board L f).weight i u)≤101:=by
  have Z (i:F):(small_board L f).weight i u=groupSize 3 4 (f ∘ put i) u+
      2*solidCount 3 (f ∘ put i) u:=by
    have :=(P i).count u
    norm_num only at this
    unfold Board.weight small_board
    simp only
    omega
  have A:=(upper4 G 0 u).2
  have B:=(upper4 G 1 u).2
  have C:=(upper4 G 2 u).2
  have D:=Duet.sizes (m:=4) f u
  norm_num only at D
  rw [Braid.row _ (by decide:(0:F)≠1) (by decide:(0:F)≠2) (by decide:(1:F)≠2)] at D ⊢
  rw [Z,Z,Z]
  omega


end Torus.Pencil.Arbor.Depth.Refract
