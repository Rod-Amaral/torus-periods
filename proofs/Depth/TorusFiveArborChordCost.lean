import TorusFiveArborChordWhole
namespace Torus.Pencil.Arbor.Depth.Chord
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

theorem price (a:ℕ):
    3*Torus.PrimeBudget.cost 3 (a+2) (4*3^a-1)=(8*a+15)*3^a:=by
  induction a with
  | zero=>rfl
  | succ a ih=>
    have H:0<3^a:=by positivity
    rw [show a+1+2=a+2+1 by omega,Torus.PrimeBudget.cost,pow_succ' 3 a,
      show (4*(3*3^a)-1)/3=4*3^a-1 by omega,
      show (8*(a+1)+15)*(3*3^a)=3*((8*a+15)*3^a)+24*3^a by ring]
    omega

theorem height (H:Feasible 3 (a+2) (2*(a+2)+c) z) (T:Tint 3 (a+2) (a+1) z f)
    (G:∀u:F,Gain (a+2) (a+2) z f u) (S:¬ConstantClass (a+2) (a+1) f):
    4*(a+1)≤9*c+1:=by
  obtain ⟨u,Q⟩:=large H T G S
  rw [pow_succ',show a+1+1=a+2 by omega] at Q
  have P:=(odd_index (by omega:1<a+2) (by decide:2<3)).trans (H.index_le (by omega))
  have J:=Canopy.cost_bound (b:=c-1) H (by omega) (G u)
  have E:=Torus.PrimeBudget.monotone (by decide:0<3) (a+2)
    (show 4*3^a-1≤groupSize 3 (a+2) f u-1 by omega)
  have W:=Nat.mul_le_mul_left 3 ((le_trans (Nat.le_add_right _ _) E).trans J)
  rw [price,show c-1+1=c by omega,pow_succ',←mul_assoc (2*c+1),←mul_assoc 3] at W
  have :=Nat.le_of_mul_le_mul_right W (Nat.pow_pos (by decide:0<3))
  omega

end Torus.Pencil.Arbor.Depth.Chord
