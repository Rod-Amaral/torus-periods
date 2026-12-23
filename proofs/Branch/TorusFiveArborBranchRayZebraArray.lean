import TorusFiveArborBranchRayZebraTwelve
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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
open Torus.Pencil.Arbor.Depth.BranchRay.Route


def codes:List ℕ:=[1314,1413,11214,11412,21213,21312,31212,40914,41013,41112,41211,41310,41409,50814,50913,51012,51210,51309,51408,60813,60912,61209,61308,70812,71208,80514,80613,80712,81207,81306,81405,90414,90513,90612,91206,91305,91404,100413,100512,101205,101304,110412,111204,120114,120213,120312,120411,120510,120609,120708,120807,120906,121005,121104,121203,121302,121401,130014,130212,130410,130509,130608,130806,130905,131004,131202,131400,140013,140112,140409,140508,140805,140904,141201,141300]

def code (M:F→ℕ):ℕ:=10000*M 0+100*M 1+M 2

def entry (a:ℕ) (u:F):ℕ:=
  if u=0 then a/10000 else if u=1 then a/100%100 else a%100

def read (a b:ℕ) (r i u:F):ℕ:=
  if i=0 then entry a u else if i=1 then entry b u else
  27-(entry a (u+r)+entry b (u-r))

abbrev top (M:F→ℕ):ℕ:=max (M 0) (max (M 1) (M 2))
abbrev lo (M:F→ℕ):ℕ:=min (M 0) (min (M 1) (M 2))

def hit (M:F→F→ℕ) (i u r:F):ℕ:=if M i u=0 then 0 else Matrix.rays M i u r
def peak (M:F→F→ℕ) (i r:F):ℕ:=top (fun u=>hit M i u r)

abbrev Paid (M:F→F→ℕ) (r:F) (i:F):Prop:=
  peak M i (-r)≤27 ∧
  (4≤lo (M i) → top (M i)≤12 → ∃u:F,M i u=12 ∧ Matrix.rays M i u (-r)<13) ∧
  ∀u:F,12≤M i u → 13≤Matrix.rays M i u (-r) →
    peak M i r+peak M i (-r)+sumcol M u+2*M i u+(if M i u=12 then 33 else 39)≤135

abbrev Form (M:F→F→ℕ) (r:F):Prop:=
  (∀i u:F,M i u=3 ∨ M i u=12 ∧ 13≤Matrix.rays M i u (-r)) ∧
  (∀u:F,sumcol M u=27)

set_option synthInstance.maxSize 9000
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192

theorem finite_read:∀a∈codes,∀b∈codes,∀r:F,r≠0 →
    let M:=read a b r
    M 2 0+M 2 1+M 2 2=27 → 12≤top (M 2) → top (M 2)≤14 →
    (∀i:F,Paid M r i) → Form M r:=by decide +kernel

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
