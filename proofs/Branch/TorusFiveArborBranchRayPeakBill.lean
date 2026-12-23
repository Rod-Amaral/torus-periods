import TorusFiveArborBranchRayPeakTogether
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


theorem Basin.bill (G:Basin z g) (M:Mixed g) (L:High (matrix g 2)<18)
    (N:9≤groupSize 3 3 g A) (Q:Below z g A):
    PartialPrefix 3 3 5 z g A ∧ ∃y<3^3,g y=A ∧
      groupSize 3 3 g A+11≤need 3 2 5 z y ∧
      5*groupSize 3 3 g A+9≤3*need 3 2 5 z y:=by
  obtain ⟨i,D,K,P,T⟩:=G.pick M L N
  have B₁:groupSize 3 3 g A≤18:=by
    rw [matrix_sum g 2]
    unfold High at L
    rcases Torus.Pencil.Trio.cases3 A with rfl|rfl|rfl <;> omega
  unfold matrix at K
  have U₁:PartialPrefix 3 3 5 z g A:=by
    apply Peak.gather G.good.lip (agree_digit G.color A) T (by omega)
    intro r R x X C
    have := Q _ R _ X C
    norm_num only [Nat.reduceAdd]
    omega
  have U₂:=G.gather M D P T Q B₁
  obtain ⟨j,J,V⟩:=(G.table M i).2.2 _ D
  have H:=G.good.restrict i
  have U₃:PartialPrefix 3 1 5 (child (child z i) j) ((g ∘ put i) ∘ put j) A:=by
    apply Peak.raise (G.grow P V)
    intro r R y Y C
    have W:=Q.bound G.good.lip B₁ R (i:=i) (put_lt j Y) C
    rw [load_step H.lip] at W
    norm_num at W ⊢;omega
  obtain ⟨y,Y,C,A₁⟩:=first_bill (H.restrict j).lip U₃ J
  have D₁:=price_step H.lip U₂ (i:=j) Y C 2
  have D₂:=price_step G.good.lip U₁ (i:=i) (put_lt j Y) C 2
  refine ⟨U₁,_,put_lt i (put_lt j Y),C,?_⟩
  unfold matrix at D J
  norm_num only [Nat.reduceAdd] at D₁ D₂
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
