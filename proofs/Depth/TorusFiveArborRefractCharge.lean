import TorusFiveArborRefractCost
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

structure Charge (k a b d:ℕ) (f:ℕ→F) (u:F) (z:ℕ→ℤ) (p:ℕ):Prop where
  good:Feasible 3 (k+1+a+1) (k+1+a+1+(b+d+1)) z
  tint:Tint 3 (k+1+a+1) a z f
  gain:Gain (k+1+a+1) d z f u
  room:∀x<3^(k+1+a+1),f x=u→Reserve.need (k+1+a+1) b d z x≤p

theorem Charge.row (G:Charge k (a+1) b d f u z p) (J:0<groupSize 3 (a+1) (f ∘ put i) u):
    ∃q:ℕ,Charge k a b d (f ∘ put i) u (child z i) q ∧
      3^(k+1)*groupSize 3 (a+2) f u+3*q≤3^(k+1)*groupSize 3 (a+1) (f ∘ put i) u+p:=by
  have E:=scale (k:=k+1) (t:=a) (Lip.sub G.good.lip i) (G.tint.down G.good.lip i) u
  have A:0<groupSize 3 (k+1+a+1) (f ∘ put i) u:=by rw [E];positivity
  obtain ⟨x,X,C⟩:=Wave.present_iff.mpr A
  have B (y:ℕ) (Y:y<3^(k+1+a+1)) (W:f (put i y)=u):=
    le_trans (Trail.fee G.good.lip G.gain.share (i:=i) Y W b)
      (Nat.add_le_add_left (G.room _ (put_lt i Y) W) _)
  let q:=(groupSize 3 (k+1+a+1) (f ∘ put i) u+p-groupSize 3 (k+1+(a+1)+1) f u)/3
  have H:=G.good
  rw [show k+1+(a+1)+1+(b+d+1)=k+1+a+1+(b+d+1)+1 by omega] at H
  refine ⟨q,⟨H.restrict i,G.tint.down G.good.lip i,G.gain.down i,?_⟩,?_⟩
  · intro y Y W
    have :=B y Y W
    unfold q
    simp only [show k+1+(a+1)=k+1+a+1 by omega] at this ⊢
    omega
  have V:=B x X C
  have D:=scale G.good.lip G.tint u
  rw [show a+1+1=a+2 by omega] at D
  unfold q
  simp only [show k+1+(a+1)=k+1+a+1 by omega] at D V ⊢
  omega

theorem Charge.cost (G:Charge k a b d f u z p) (J:0<groupSize 3 (a+1) f u):
    3*(3^(k+1)*Torus.PrimeBudget.cost 3 (a+1) (groupSize 3 (a+1) f u-1))+
      2*(k+1)*3^(k+1+(a+1))+Reserve.penalty k*3^(k+(a+1))≤3*p:=by
  obtain ⟨x,X,C,V⟩:=Reserve.bill (k:=k) (t:=a+1) (b:=b) G.good G.gain
    (Canopy.blocks G.good.lip G.tint u) (scale G.good.lip G.tint u) J
  exact V.trans (Nat.mul_le_mul_left 3 (G.room x X C))

end Torus.Pencil.Arbor.Depth.Refract
