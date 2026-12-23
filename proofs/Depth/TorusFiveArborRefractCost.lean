import TorusFiveArborRefractPlain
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

theorem price_bound (H:Feasible 3 (k+1+(a+1)+1) (2*(k+1+(a+1)+1)+c) z)
    (T:Tint 3 (k+1+(a+1)+1) (a+1) z f)
    (G:∀u:F,Gain (k+1+(a+1)+1) (a+2) z f u)
    (S:¬ConstantClass (a+2) (a+1) f):
    8*(a+1)+3*Reserve.penalty k≤18*c+2:=by
  obtain ⟨u,Q⟩:=large_color H T G S
  rw [scale H.lip T,pow_add,mul_left_comm 4,mul_left_comm 3] at Q
  have E:=Nat.le_of_mul_le_mul_left Q (Nat.pow_pos (by decide:0<3))
  rw [pow_succ',show a+1+1=a+2 by omega] at E
  have J:4*3^a≤groupSize 3 (a+2) f u:=by omega
  have V:0<3^a:=by positivity
  have P:=Reserve.compressed H T (G u) (scale H.lip T u) (by rw [show a+1+1=a+2 by omega];omega)
  have Y:=Torus.PrimeBudget.monotone (by decide:0<3) (a+2)
    (show 4*3^a-1≤groupSize 3 (a+2) f u-1 by omega)
  have W:=le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 ((Nat.le_add_right _ _).trans Y))
    (Reserve.penalty k*3^(a+1))) P
  rw [Chord.price,pow_succ' 3 a,←mul_assoc (Reserve.penalty k),←mul_assoc (2*c+1),
    ←mul_assoc 3,←add_mul] at W
  have :=Nat.le_of_mul_le_mul_right W (Nat.pow_pos (by decide:0<3))
  omega

theorem monochrome (H:Feasible 3 (k+1+(a+1)+1) (2*(k+1+(a+1)+1)+c) z)
    (T:Tint 3 (k+1+(a+1)+1) (a+1) z f)
    (G:∀u:F,Gain (k+1+(a+1)+1) (a+2) z f u)
    (I:18*c+2<8*(a+1)+3*Reserve.penalty k):
    ∃i u:F,0<solidCount a (f ∘ put i) u:=by
  have V:ConstantClass (a+2) (a+1) f:=by
    by_contra S
    exact I.not_ge (price_bound H T G S)
  obtain ⟨u,U⟩:=Rift.frozen_hard V
  obtain ⟨i,E⟩:=Quota.contains U
  exact ⟨i,u,E⟩

end Torus.Pencil.Arbor.Depth.Refract
