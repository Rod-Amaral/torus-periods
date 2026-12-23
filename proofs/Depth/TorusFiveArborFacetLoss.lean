import TorusFiveArborRefractEvery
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

theorem loss27 (H:Feasible 3 3 (3+(3+d+1)) z) (E:Deep 3 0 3 d z):
    ∃x<27,19≤waste 3 3 (3+d) z x:=by
  induction d generalizing z with
  | zero=>exact Wave.minimal_27 H
  | succ d ih=>
    have Q:Quiet 3 3 z:=(deep_one (m:=2) H.lip).mp
      (fun x X y Y j J B=>(pow_dvd_pow _ (show j+1≤j+(d+1) by omega)).trans (E x X y Y j J B))
    have R:Dilated 3 3 z (Torus.Tree.cut 3 3 z):=fun _ X _ Y=>cut_diff H.lip Q X Y
    obtain ⟨x,X,W⟩:=ih (H.cut Q) ((R.deep d).mp E)
    exact ⟨x,X,W.trans (waste_shift H.lip Q X (3+d))⟩

theorem floor27 (G:Charge 1 0 3 d f u z p) (J:0<solidCount 0 f u):73≤p:=by
  have H:Feasible 3 3 (3+(3+d+1)) z:=G.good
  have S:Solid 3 3 f u:=G.solid J
  have D:Gain 3 d z f u:=G.gain
  have W:Deep 3 0 3 d z:=by
    intro x X y Y j _ B
    by_cases R:j<3
    · exact gain_level H.lip D X Y (S x X) (S y Y) R B
    have V:x≡y [MOD 3^3]:=by
      rw [Nat.modEq_iff_dvd,Nat.cast_pow]
      exact (pow_dvd_pow _ (show 3≤j by omega)).trans B
    rw [V.eq_of_lt_of_lt X Y,sub_self]
    exact dvd_zero _
  obtain ⟨x,X,E⟩:=loss27 H W
  rw [Reserve.reserve H.lip D S] at E
  have V:=Canopy.deep_full H.lip D S X 3
  have A:Reserve.need 3 3 d z x≤p:=G.room x X (S x X)
  unfold Reserve.need at A
  norm_num only at V
  omega

end Torus.Pencil.Arbor.Depth.Facet
