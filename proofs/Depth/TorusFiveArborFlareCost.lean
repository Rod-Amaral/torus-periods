import TorusFiveArborFlareDue
namespace Torus.Pencil.Arbor.Depth.Flare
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
open Torus.Pencil.Arbor.Depth.Braid Torus.Pencil.Arbor.Depth.Trine
variable {c:ℕ}

theorem price (H:Feasible 3 (k+1+t+1) (k+1+t+1+(b+d+1)) z)
    (T:Tint 3 (k+1+t+1) t z f)
    (G:Path (k+1) d (t+1) z f u)
    (M:3^(k+1+t+1)<2*groupSize 3 (k+1+t+1) f u):
    ∃x<3^(k+1+t+1),f x=u ∧
      (3*(t+1)+6*(k+1)+Reserve.penalty k)*3^(k+1+t)≤3*Reserve.need (k+1+t+1) b d z x:=by
  have B:=Canopy.blocks (k:=k+1) H.lip T u
  obtain ⟨a,E⟩:=B.multiple
  rw [←add_assoc] at E
  have P:0<3^(k+1):=by positivity
  have Q:3^(t+1)<2*a:=by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^(k+1))
    rw [mul_left_comm _ 2,←pow_add,←add_assoc,←E]
    exact M
  rw [show k+1+t+1=k+1+(t+1) by omega] at H E
  obtain ⟨x,X,Y,W⟩:=Trail.bill (D:=d) (b:=b) H G B E (by
    have R:0<3^t:=by positivity
    omega)
  rw [←add_assoc] at X W
  rw [show k+(t+1)=k+1+t by omega] at W
  have R:=Torus.PrimeBudget.monotone (by decide:0<3) (t+1) (show 3^(t+1)/2≤a-1 by omega)
  rw [Reserve.half_cost] at R
  have J:=Nat.mul_le_mul_left (3^(k+1)) (le_trans (Nat.le_add_right _ _) R)
  rw [mul_left_comm _ (t+1),←pow_add] at J
  rw [pow_succ' 3 (k+1+t),←mul_assoc (2*(k+1)),show 2*(k+1)*3=6*(k+1) by omega] at W
  refine ⟨x,X,Y,?_⟩
  rw [add_mul,add_mul (3*(t+1)),mul_assoc 3]
  omega

end Torus.Pencil.Arbor.Depth.Flare
