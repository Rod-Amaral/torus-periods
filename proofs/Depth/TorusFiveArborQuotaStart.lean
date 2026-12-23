import TorusFiveArborBloomModel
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

structure Bill (d a:ℕ) (f:ℕ→F) (u:F) (z:ℕ→ℤ) (p:ℕ):Prop where
  good:Feasible 3 (a+1) (a+1+(1+d+1)) z
  gain:Gain (a+1) d z f u
  room:∀x<3^(a+1),f x=u→Reserve.need (a+1) 1 d z x≤p

theorem Bill.row (G:Bill d (a+1) f u z p) (J:0<groupSize 3 (a+1) (f ∘ put i) u):
    ∃q:ℕ,Bill d a (f ∘ put i) u (child z i) q ∧
      groupSize 3 (a+2) f u+3*q≤groupSize 3 (a+1) (f ∘ put i) u+p:=by
  obtain ⟨x,X,C⟩:=Wave.present_iff.mpr J
  have B (y:ℕ) (Y:y<3^(a+1)) (W:f (put i y)=u):=
    le_trans (Trail.fee G.good.lip G.gain.share (i:=i) Y W 1)
      (Nat.add_le_add_left (G.room _ (put_lt i Y) W) _)
  let q:=(groupSize 3 (a+1) (f ∘ put i) u+p-groupSize 3 (a+2) f u)/3
  have H:=G.good
  rw [show (a+1+1)+(1+d+1)=a+1+(1+d+1)+1 by omega] at H
  refine ⟨q,⟨H.restrict i,G.gain.down i,?_⟩,?_⟩
  · intro y Y W
    have :=B y Y W
    rw [show a+1+1=a+2 by omega] at this
    unfold q
    omega
  have :=B x X C
  rw [show a+1+1=a+2 by omega] at this
  unfold q
  omega

theorem Bill.cost (G:Bill d a f u z p) (J:0<groupSize 3 (a+1) f u):
    Torus.PrimeBudget.cost 3 (a+1) (groupSize 3 (a+1) f u-1)≤p:=by
  obtain ⟨x,X,C,V⟩:=Canopy.pressure G.good.lip G.gain J 1
  have :=G.room x X C
  unfold Reserve.need at this
  omega

theorem tree_sum (f:ℕ→F) (u:F) (a:ℕ):
    solidCount (a+1) f u=solidCount a (f ∘ put (0:F)) u+solidCount a (f ∘ put (1:F)) u+
      solidCount a (f ∘ put (2:F)) u:=by
  rw [solidCount,Wing.sum3 _ 0,zero_add,show (0:F)-1=2 by decide]

end Torus.Pencil.Arbor.Depth.Quota
