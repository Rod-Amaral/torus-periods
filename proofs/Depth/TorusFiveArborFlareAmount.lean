import TorusFiveArborFlareCost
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

theorem enough (L:0<N) (E:(3*(t+1)+6*(k+1)+Reserve.penalty k)*N≤3*B)
    (R:q+3*B≤p+A) (V:p+2*N≤q)
    (U:A≤(2*(k+c+1)+1)*(3*N)):
    t+1+min (k+1) 2≤2*c:=by
  by_contra! J
  have K:(2*(k+c+1)+1)*3<3*(t+1)+6*(k+1)+Reserve.penalty k+2:=by
    unfold Reserve.penalty
    split <;> omega
  have Z:=Nat.mul_lt_mul_of_pos_right K L
  rw [mul_assoc,add_mul _ 2] at Z
  omega

theorem upper (H:Feasible 3 (k+1+t+2) (2*(k+1+t+2)+c) z)
    (T:Tint 3 (k+1+t+2) (t+1) z f)
    (G:Path (k+1) (t+2) (t+1) (child z i) (f ∘ put i) u)
    (M:3^(k+1+t+1)<2*groupSize 3 (k+1+t+1) (f ∘ put i) u)
    (P:groupSize 3 (k+1+t+1) (f ∘ put i) u+2*3^(k+1+t)≤groupSize 3 (k+1+t+2) f u):
    t+1+min (k+1) 2≤2*c:=by
  have R:Feasible 3 (k+1+t+1) (k+1+t+1+(k+c+(t+2)+1)) (child z i):=by
    rw [show 2*(k+1+t+2)+c=k+1+t+1+(k+c+(t+2)+1)+1 by omega] at H
    exact H.restrict i
  obtain ⟨x,X,Y,W⟩:=price (b:=k+c) R (T.down H.lip i) G M
  have Z:PartialPrefix 3 (k+1+t+2) (t+2) z f u:=
    fun _ X C₁ _ Y C₂=>(T.diff X Y).mp (C₁.trans C₂.symm)
  have U:=Trail.fee H.lip Z (i:=i) X Y (k+c)
  have J:=Reserve.upper (b:=k+c) (D:=t+2) H (by omega) (put_lt i X)
  rw [pow_succ'] at J
  exact enough (by positivity) W U P J

end Torus.Pencil.Arbor.Depth.Flare
