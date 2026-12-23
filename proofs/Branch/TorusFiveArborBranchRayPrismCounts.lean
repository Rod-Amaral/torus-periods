import TorusFiveArborBranchRayZebraClosed
namespace Torus.Pencil.Arbor.Depth.BranchRay.Prism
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
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}


abbrev Row (g:ℕ→F) (i A B C h:F):Prop:=
  matrix (g ∘ put i) 1 h B=2 ∧ matrix (g ∘ put i) 1 h C=1 ∧
  ∀k:F,k≠h → matrix (g ∘ put i) 1 k A=2

abbrev Pattern (M:F→F→ℕ) (A B C:F):Prop:=
  ∃h:F,M h B=2 ∧ M h C=1 ∧ ∀k:F,k≠h → M k A=2

structure Scene (z:ℕ→ℤ) (g:ℕ→F) (A B C:F):Prop where
  basin:Basin z g
  ab:A≠B
  ac:A≠C
  bc:B≠C
  first:PartialPrefix 3 3 5 z g A
  second:PartialPrefix 3 3 5 z g B
  count:∀i:F,matrix g 2 i A=4 ∧ matrix g 2 i B=4 ∧ matrix g 2 i C=1

theorem Scene.swap (G:Scene z g A B C):Scene z g B A C:=
  ⟨G.basin,G.ab.symm,G.bc,G.ac,G.second,G.first,
    fun i=>⟨(G.count i).2.1,(G.count i).1,(G.count i).2.2⟩⟩

set_option synthInstance.maxSize 8000
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem finite_row:∀a b c d e f:F,
    let M:=fun j=>Pure.count (tri a b c j) (tri d e f j)
    (∀j u:F,M j u≤2) →
    ∀A B C:F,A≠B → A≠C → B≠C → sumcol M A=4 → sumcol M B=4 → sumcol M C=1 →
    Pattern M A B C ∨ Pattern M B A C:=by decide +kernel

theorem Scene.row (G:Scene z g A B C) (i:F):
    (∃h:F,Row g i A B C h) ∨ ∃h:F,Row g i B A C h:=by
  obtain ⟨a,b,K⟩:=row_data (G.basin.good.restrict i) (G.basin.color.down G.basin.good.lip i)
  have V:=finite_row (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at V
  dsimp only at V
  have L (j u:F):Pure.count (a j) (b j) u=matrix (g ∘ put i) 1 j u:=
    congrFun (congrFun K.symm j) u
  simp only [←K,L] at V
  have H (u:F):sumcol (matrix (g ∘ put i) 1) u=matrix g 2 i u:=(matrix_sum _ 1 _).symm
  exact V (G.basin.table (mixed G.basin) i).2.1 A B C G.ab G.ac G.bc
    ((H A).trans (G.count i).1) ((H B).trans (G.count i).2.1) ((H C).trans (G.count i).2.2)

end Torus.Pencil.Arbor.Depth.BranchRay.Prism
