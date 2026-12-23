import TorusFiveArborBranchRayMatrixProfile
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tile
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

def Tall (f:ℕ→F) (h u:F):Prop:=
  ∃e:F,∀k:F,k≠e → matrix (f ∘ put h) 1 k u=2

abbrev many (M:F→F→ℕ) (u:F):Prop:=
  ∃e:F,∀k:F,k≠e → M k u=2

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem pair_table:∀a b c d e f:F,let A:=tri a b c
    let B:=tri d e f
    let M:=fun j=>count (A j) (B j)
    (∀j u:F,M j u≤2) →
    (∀u:F,sumcol M u=5 → many M u) ∧ (∀u:F,sumcol M u=1 → ∃v:F,v≠u ∧ many M v):=
  by decide +kernel

theorem tall (G:Clan z f A B i l x) (h:F):
    let g:=Matrix.next z i
    (∀u:F,matrix g 2 h u=5 → Tall g h u) ∧
    (∀u:F,matrix g 2 h u=1 → ∃v:F,v≠u ∧ Tall g h v):=by
  intro g
  obtain ⟨a,b,K⟩:=row_data (G.good.restrict h) (G.color.down G.good.lip h)
  have D:=pair_table (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [tri_eta,tri_eta] at D
  dsimp only at D
  have L (j u:F):count (a j) (b j) u=matrix (Matrix.next z i ∘ put h) 1 j u:=
    congrFun (congrFun K.symm j) u
  simp only [←K,L] at D
  have V:matrix g 2 h=sumcol (matrix (g ∘ put h) 1):=funext (matrix_sum _ 1)
  rw [V]
  exact D (G.rows h).2.1

def part (g:ℕ→F) (h k u:F):Finset ℕ:=band 3 1 (g ∘ put h) k u |>.image (put h)

theorem part_count (g:ℕ→F) (h k u:F):
    (part g h k u).card=matrix (g ∘ put h) 1 k u:=by
  rw [part,card_image_of_injective _ (put_injective h),band_card]
  rfl

theorem part_info (Z:y∈part g h k₀ g₀):y<3^3 ∧ g y=g₀ ∧ ∃v<3,y=put h (put k₀ v):=by
  obtain ⟨a,Y,rfl⟩:=mem_image.mp Z
  obtain ⟨b,U,rfl⟩:=mem_image.mp Y
  obtain ⟨V,C⟩:=mem_filter.mp U
  have X:=mem_range.mp V
  exact ⟨put_lt h (put_lt k₀ X),C,b,X,rfl⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Tile
