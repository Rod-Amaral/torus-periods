import TorusFiveArborConfluenceSix
namespace Torus.Pencil.Arbor.Depth.Confluence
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
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}

def marks:List ℕ:=[1314,1413,11214,11412,21213,21312,31212,40914,41013,41310,41409,50814,50913,51309,51408,60813,61308,80514,80613,81306,81405,90414,90513,91305,91404,100413,101304,120114,120213,120312,121203,121302,121401,130014,130212,130410,130509,130608,130806,130905,131004,131202,131400,140013,140112,140409,140508,140805,140904,141201,141300]
def heads:List ℕ:=[120114,120213,120312,121203,121302,121401,130014,130212,130410,130509,130608,130806,130905,131004,131202,131400,140013,140112,140409,140508,140805,140904,141201,141300]

def peak (M:F→F→ℕ) (r:F):ℕ:=
  max (Zebra.peak M 0 r) (max (Zebra.peak M 1 r) (Zebra.peak M 2 r))

abbrev Dominant (M:F→F→ℕ) (i u:F):Prop:=
  13≤M i u → 0<Matrix.rays M i u 1 → 0<Matrix.rays M i u 2 →
    peak M 1+peak M 2+sumcol M u+2*M i u≤96

abbrev Strict (M:F→F→ℕ) (i u:F):Prop:=
  0<Matrix.rays M i u 1 ∧ 0<Matrix.rays M i u 2 ∧
  (16≤Matrix.rays M i u 1 ∨ 16≤Matrix.rays M i u 2)

abbrev Twin (M:F→F→ℕ) (i u v:F):Prop:=
  M i u=12 ∧ M i v=12 ∧ u≠v ∧ Strict M i u ∧ Strict M i v ∧
  10≤Matrix.rays M i u 1 ∧ 10≤Matrix.rays M i u 2 ∧
    67≤peak M 1+peak M 2+sumcol M u

abbrev criterion (M:F→F→ℕ):Prop:=
  (∀i u:F,Dominant M i u) →
  (∀i u:F,0<M i u → Matrix.rays M i u 1≤27 ∧ Matrix.rays M i u 2≤27) →
  (∀i u v:F,¬Twin M i u v) →
  ((∀i u:F,M i u=M 0 u) ∧ Zebra.top (M 0)=12)

abbrev test (a:ℕ):Prop:=∀b∈marks,∀c∈marks,criterion (Survey.sample a b c)

set_option synthInstance.maxSize 12000
set_option maxHeartbeats 12000000

theorem mark_in:∀a∈Zebra.codes,Zebra.top (Zebra.entry a)=12 → Zebra.lo (Zebra.entry a)<4 →
    a∈marks:=by decide +kernel

theorem mark_large:∀a∈Zebra.codes,13≤Zebra.top (Zebra.entry a) → a∈marks:=by decide +kernel
theorem head_in:∀a∈marks,12≤Zebra.entry a 0 → a∈heads:=by decide +kernel

end Torus.Pencil.Arbor.Depth.Confluence
