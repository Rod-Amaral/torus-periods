import TorusFiveArborBranchRayValeRidge
namespace Torus.Pencil.Arbor.Depth.BranchRay.Vale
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
variable {α₀ β₀ χ₀ : ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Prism


theorem Ridge.equal (G:Ridge z g) (i A:F):groupSize 3 5 g A=3*matrix g 4 i A:=by
  rw [row_sum (i:=i) 4 g A zero_ne_one]
  change matrix g 4 i A+(matrix g 4 (i+1) A+matrix g 4 (i-1) A)=_
  rw [G.even A (i+1) i,G.even A (i-1) i]
  omega

theorem Ridge.toll (G:Ridge z g) (X:x<3^5) (i B:F) (R:r≠0):
    81≤Flow.toll 3 5 z x 5 r+matrix g 4 i B:=by
  obtain ⟨y,Y,U⟩:=Peak.hit G.good.lip G.color (G.pos i B) r
  have K:=U.trans (show load 5 5 r z y≤Flow.toll 3 5 z x 5 r from
    toll_ge Y (prefix_tint G.color x X y Y) r)
  have :=G.ray R i B
  omega

theorem Ridge.fee (G:Ridge z g) (X:x<3^4) (C:g (put i x)=A) (B:F):
    2*matrix g 4 i A + 3*need 4 1 6 (child z i) x≤243+2*matrix g 4 i B:=by
  have T:=G.budget.three (put_lt i X)
  rw [flow_parts] at T
  have :=G.toll (put_lt i X) i B one_ne_zero
  have :=G.toll (put_lt i X) i B (by decide:(2:F)≠0)
  have V:=price_step G.good.lip (agree_digit G.color A) (i:=i) X C 1
  rw [G.equal i A] at V
  change _≤matrix g 4 i A+need 5 1 6 z (put i x) at V
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at V T
  omega

theorem Ridge.paid (G:Ridge z g) (X:x<3^3) (C:g (put i (put h x))=A) (B:F)
    (Q:PartialPrefix 3 4 6 (child z i) (g ∘ put i) A):
    5*matrix g 4 i A+9*need 3 1 6 (child (child z i) h) x≤
      243+2*matrix g 4 i B+3*matrix (g ∘ put i) 3 h A:=by
  have T:=G.fee (put_lt h X) C B
  have V:=price_step (G.good.restrict i).lip Q (i:=h) X C 1
  unfold matrix
  unfold matrix at T
  norm_num only [Nat.reduceAdd] at V
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Vale
