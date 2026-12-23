import TorusFiveArborBranchRaySummitMixed
namespace Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak


theorem forbid_level (H:Feasible 3 (b+3) (b+3+(k+(t+2)+1)) z)
    (W:Flow.Budget 3 (b+2) k (t+2) (2*b+3) z):
    ¬Prefix 3 (b+3) (t+2+b) z:=by
  intro P
  rw [show t+2+b=t+1+(b+1) by omega] at P
  obtain ⟨y,Y,L⟩:=ladder (m:=b+1) H P
  apply (show ¬(5+6*(b+1))*3^(b+1)≤(2*b+3)*3^(b+2) by
    rw [show 3^(b+2)=3*3^(b+1) by ring,←mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right (by omega:(2*b+3)*3<5+6*(b+1)) (by positivity:0<(3:ℕ)^(b+1))).not_ge)
  exact L.trans (W.three Y)

theorem descend (H:Feasible 3 (b+2+j+1) (b+2+j+1+(k+(t+2+j)+1)) z)
    (W:Flow.Budget 3 (b+2+j) k (t+2+j) (2*b+3) z)
    (P:Prefix 3 (b+2+j+1) (t+1+j) z) (X:x<3^(b+2+j+1))
    (V:∀y:ℕ,y<3^(b+2+j+1) → (3:ℤ)^j∣(y:ℤ)-x → (3:ℤ)^(t+2+b+j)∣z y-z x):
    False:=by
  induction j generalizing z x k with
  | zero=>
    apply forbid_level H W
    intro u U v Y
    have :=dvd_sub (V _ Y (by simp)) (V _ U (by simp))
    rwa [sub_sub_sub_cancel_right] at this
  | succ j ih=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    have T:Prefix 3 (b+2+j+1+1) (t+2+j) z:=by
      rwa [show t+2+j=t+1+(j+1) by omega]
    have H₁:Feasible 3 (b+2+j+1+1) (b+2+j+1+(k+1+(t+2+j)+1)+1) z:=by
      rwa [show b+2+j+1+(k+1+(t+2+j)+1)+1=b+2+(j+1)+1+(k+(t+2+(j+1))+1) by omega]
    have W₁:Flow.Budget 3 (b+2+j+1) k (t+2+j+1) (2*b+3) z:=W
    have W₂:=W₁.down H₁ T i
    apply ih (H₁.restrict i) W₂ (P.down H.lip i) U
    intro y Y D
    have J:=V _ (put_lt i Y) (by rw [dx,pow_succ'];exact mul_dvd_mul_left _ D)
    rw [dy H.lip,show t+2+b+(j+1)=t+2+b+j+1 by rfl,pow_succ'] at J
    exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp J

theorem obstruction (H:Feasible 3 (b+2+j+1) (b+2+j+1+(b+(t+2+j)+1)) z)
    (P:Prefix 3 (b+2+j+1) (t+1+j) z) (X:x<3^(b+2+j+1)):
    ∃y:ℕ,y<3^(b+2+j+1) ∧ (3:ℤ)^j∣(y:ℤ)-x ∧ ¬(3:ℤ)^(t+2+b+j)∣z y-z x:=by
  have W:Flow.Budget 3 (b+2+j) b (t+2+j) (2*b+3) z:=by
    rw [show 2*b+3=(b+1)*(3-1)+1 by omega]
    exact Flow.root_budget H rfl
  by_contra! L
  exact descend H W P X L

end Torus.Pencil.Arbor.Depth.BranchRay.Summit
