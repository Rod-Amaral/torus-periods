import TorusFiveArborBranchRayPeakAnchor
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


theorem power (P:Strong M i A r) (R:r≠0):Both M i A:=by
  rcases P with ⟨P,Q⟩
  have K:0<Matrix.rays M i A (-r):=by rcases Q with Q|Q <;> omega
  unfold Both
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl
  · rw [show -(1:F)=2 by decide] at K;omega
  rw [show -(2:F)=1 by decide] at K;omega

theorem Basin.grow (G:Basin z g) (P:Both (matrix g 2) i A)
    (Q:Both (matrix (g ∘ put i) 1) h A):
    PartialPrefix 3 1 4 (child (child z i) h) ((g ∘ put i) ∘ put h) A:=by
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  apply raise (pair_rise H T Q)
  intro r R x X C
  have V:=Peak.blocked G.good G.color P R (put_lt h X) C
  rw [load_step H.lip] at V
  norm_num at V ⊢;omega

theorem Basin.power (G:Basin z g) (M:Mixed g) (D:4≤matrix g 2 i A)
    (P:Both (matrix g 2) i A)
    (T:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A):
    ∃y<3^2,g (put i y)=A ∧ matrix g 2 i A+1≤need 2 3 4 (child z i) y:=by
  obtain ⟨j,J,V⟩:=(G.table M i).2.2 _ D
  have H:=G.good.restrict i
  obtain ⟨y,Y,C,A₁⟩:=pay_two (H.restrict j).lip (G.grow P V) J
  have E:=price_step H.lip T (i:=j) Y C 3
  unfold matrix at J ⊢
  refine ⟨_,put_lt j Y,C,?_⟩
  norm_num only [Nat.reduceAdd] at E
  omega

theorem Basin.upper (G:Basin z g) (M:Mixed g) (D:4≤matrix g 2 i A)
    (R:r≠0) (E:Strong (matrix g 2) i A r):
    sumcol (matrix g 2) A + 2*matrix g 2 i A≤24:=by
  obtain ⟨y,Y,C,P⟩:=G.power M D (Peak.power E R) (G.tone M D R E)
  have V:=price_step G.good.lip (agree_digit G.color A) (i:=i) Y C 3
  have T:=G.low _ (put_lt i Y)
  rw [←matrix_sum]
  unfold matrix at P ⊢
  norm_num only [Nat.reduceAdd] at V ⊢
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
