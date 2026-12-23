import TorusFiveArborAtriumPay
namespace Torus.Pencil.Arbor.Depth.Atrium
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
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.BranchRay
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {v₂:F→F→ℕ}

theorem must54 (G:Pane z f A B i l x) (G':Pane z f A C₀ i l y) (N:B≠C₀):
    uniform54 (matrix (Matrix.next z i) 2):=by
  let r:=(A-B)/(i-l)
  let r':=(A-C₀)/(i-l)
  have D:=sub_ne_zero.mpr G.ne.symm
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) D
  have R':r'≠0:=div_ne_zero (sub_ne_zero.mpr G'.node.ne) D
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ D).symm
  have E':A-C₀=r'*(i-l):=(div_mul_cancel₀ _ D).symm
  have K (a:F) (P:cyclic441 (matrix (Matrix.next z i) 2) a):False:=by
    have H:=tri_same_direction G R E G' R' E' P
    rw [H,←E'] at E
    exact N (sub_right_inj.mp E)
  rcases tri_three_cases G R E with ⟨U,_⟩|⟨U,_⟩|⟨U,_⟩
  · exact U
  · exact (K _ U).elim
  exact (K _ U).elim

end Torus.Pencil.Arbor.Depth.Atrium
