import TorusFiveArborScreenCharge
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

def bucket (i:ℕ):List ℕ:=
  if i=0 then [31212,60912,61209,90612,91206,120312,120609,120906,121203] else
  if i=1 then [1314,61308,90414,91305,120114,120411,120708,121005,121302] else
  if i=2 then [1413,60813,90513,91404,120213,120510,120807,121104,121401] else
  if i=3 then [11214,40914,41211,71208,101205,130014,130608,130905,131202] else
  if i=4 then [41013,41310,100413,101304,130410,131004] else
  if i=5 then [11412,41112,41409,70812,100512,130212,130509,130806,131400] else
  if i=6 then [21213,50913,51210,80613,81207,111204,140013,140904,141201] else
  if i=7 then [21312,51012,51309,80712,81306,110412,140112,140409,141300] else
  [50814,51408,80514,81405,140508,140805]

def key (a:ℕ):ℕ:=3*(Zebra.entry a 0%3)+Zebra.entry a 1%3

def target (a b:ℕ):ℕ:=
  3*((60-(Zebra.entry a 0+Zebra.entry b 0))%3)+(60-(Zebra.entry a 1+Zebra.entry b 1))%3

theorem member:∀a∈Zebra.codes,a∈bucket (key a):=by decide +kernel

theorem Panel.marks (G:Panel z g) (i:F):Zebra.code (matrix g 3 i)∈Zebra.codes:=by
  have K:=G.basin i
  have Q:=Zebra.minimum K
  have W:=(K.profile (Summit.mixed K)).1
  simp only [High,Low,Zebra.col] at Q W
  exact Zebra.code_in (col_sum _ 3) Q.1 Q.2 W

theorem Panel.select (G:Panel z g):
    Zebra.code (matrix g 3 2)∈bucket (target (Zebra.code (matrix g 3 0))
      (Zebra.code (matrix g 3 1))):=by
  let M:=matrix g 3
  have W (u:F):M 0 u+M 1 u+M 2 u=groupSize 3 4 g u:= (matrix_sum _ 3 _).symm
  have Q (u:F):M 2 u%3=(60-(M 0 u+M 1 u))%3:=by
    have :=G.total u
    have :=W u
    have R (i:F):M i 0+M i 1+M i 2=27:=col_sum _ _
    have :=R 0
    have :=R 1
    rcases Torus.Pencil.Trio.cases3 u with rfl|rfl|rfl <;>omega
  have R (i:F):M i 0+M i 1+M i 2=27:=col_sum _ _
  have E:key (Zebra.code (M 2))=target (Zebra.code (M 0)) (Zebra.code (M 1)):=by
    simp only [key,target,Zebra.code_entry _ (R _),Q]
  rw [←E]
  exact member _ (G.marks 2)

end Torus.Pencil.Arbor.Depth.Screen
