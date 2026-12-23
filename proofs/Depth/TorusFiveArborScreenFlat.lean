import TorusFiveArborScreenPack12
namespace Torus.Pencil.Arbor.Depth.Screen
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
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey

set_option synthInstance.maxSize 12000
set_option maxHeartbeats 128000000

theorem finite:∀a∈Zebra.codes,∀b∈Zebra.codes,∀c∈bucket (target a b),allowed a b c:=by
  suffices K:∀a∈([1314,1413,11214,11412,21213,21312]++[31212,40914,41013,41112,41211,41310]++[41409,50814,50913,51012,51210,51309]++[51408,60813,60912,61209,61308,70812]++[71208,80514,80613,80712,81207,81306]++[81405,90414,90513,90612,91206,91305]++[91404,100413,100512,101205,101304,110412]++[111204,120114,120213,120312,120411,120510]++[120609,120708,120807,120906,121005,121104]++[121203,121302,121401,130014,130212,130410]++[130509,130608,130806,130905,131004,131202]++[131400,140013,140112,140409,140508,140805]++[140904,141201,141300]:List ℕ),∀b∈Zebra.codes,∀c∈bucket (target a b),allowed a b c by
    exact K
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨case0,case1⟩,case2⟩,case3⟩,case4⟩,case5⟩,case6⟩,case7⟩,case8⟩,case9⟩,case10⟩,case11⟩,case12⟩

theorem Panel.repeat (G:Panel z g) (i u:F):matrix g 3 i u=matrix g 3 0 u:=
  (G.read finite).1 i u

theorem Panel.maximum (G:Panel z g) (i:F):Zebra.top (matrix g 3 i)=12:=by
  rw [funext (G.repeat i)]
  exact (G.read finite).2

end Torus.Pencil.Arbor.Depth.Screen
