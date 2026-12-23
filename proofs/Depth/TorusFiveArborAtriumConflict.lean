import TorusFiveArborAtriumFour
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

theorem conflict (G:Pane z f A B i l x) (Q:uniform54 (matrix (Matrix.next z i) 2))
    (D:Rows54 (Matrix.next z i) U₀ V E₀) (N:h≠i) (P:Mesh.cells z f A h U₀=15):False:=by
  let r:=(U₀-V)/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr D.diff) (sub_ne_zero.mpr N)
  have E:U₀-V=r*(h-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm
  obtain ⟨v,Y,W,Z⟩:=tri_strike54 G D (enough_four D Q) R
  change tint 3 4 z (put i v)=V at W
  have K:=tri_one_cost G.node Y (G.all _ Y) N (U₀:=U₀) (r:=r) (by rwa [W])
  have J:=G.node.margin 4 (by decide) (by decide) r R _ (put_lt i Y) (G.all _ Y)
  rw [load_step G.node.good.lip] at J
  omega

end Torus.Pencil.Arbor.Depth.Atrium
