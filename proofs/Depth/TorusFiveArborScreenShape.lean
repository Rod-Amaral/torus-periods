import TorusFiveArborScreenTen
import TorusFiveArborScreenFlat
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

theorem Panel.min (G:Panel z g) (i:F):Zebra.lo (matrix g 3 i)=3:=by
  have B:=G.basin i
  have V:High (matrix (g ∘ put i) 2)=12:=by simp only [High,Zebra.col];exact G.maximum i
  have L:=small B V.le
  have T:=(B.profile (Summit.mixed B)).1
  rw [V] at T
  have C:∀k∈Peak.chart,k<1200 ∨ k=1203 ∨ 1204≤k:=by decide
  have :=C _ T
  have Q:Low (matrix (g ∘ put i) 2)=3:=by omega
  simp only [Low,Zebra.col] at Q
  exact Q

theorem Panel.positions (G:Panel z g):∃A B C:F,A≠B ∧ A≠C ∧ B≠C ∧
    ∀i:F,matrix g 3 i A=12 ∧ matrix g 3 i B=12 ∧ matrix g 3 i C=3:=by
  have V:=G.maximum 0
  have L:=G.min 0
  have K:matrix g 3 0 0+matrix g 3 0 1+matrix g 3 0 2=27:=col_sum _ _
  unfold Zebra.top at V
  unfold Zebra.lo at L
  by_cases W:matrix g 3 0 0=3
  · refine ⟨1,2,0,by decide,by decide,by decide,fun i=>?_⟩
    rw [G.repeat i 0,G.repeat i 1,G.repeat i 2];omega
  by_cases J:matrix g 3 0 1=3
  · refine ⟨0,2,1,by decide,by decide,by decide,fun i=>?_⟩
    rw [G.repeat i 0,G.repeat i 1,G.repeat i 2];omega
  refine ⟨0,1,2,by decide,by decide,by decide,fun i=>?_⟩
  rw [G.repeat i 0,G.repeat i 1,G.repeat i 2];omega

theorem Panel.rays (G:Panel z g) (i u:F) (R:r≠0):
    matrix g 3 i u+Matrix.rays (matrix g 3) i u r=27:=by
  have E:=three_labels (g ∘ put i) 3 u R
  change matrix g 3 i u+matrix g 3 i (u+r)+matrix g 3 i (u-r)=27 at E
  rw [Matrix.rays,G.repeat (i+1),G.repeat (i-1),←G.repeat i,←G.repeat i,←add_assoc]
  exact E

theorem Panel.light (G:Panel z g) (D:matrix g 3 i A=12) (R:r≠0)
    (X:x<3^3) (C:g (put i x)=A):load 3 4 r (child z i) x≤4:=by
  have E:=G.rays i A R
  have Q:=Peak.limit G.good G.color R (i:=i) X C
  norm_num only [Nat.reducePow] at Q
  omega

end Torus.Pencil.Arbor.Depth.Screen
