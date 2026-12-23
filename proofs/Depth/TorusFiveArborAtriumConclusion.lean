import TorusFiveArborAtriumConflict
namespace Torus.Pencil.Arbor.Depth.Atrium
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
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.BranchRay
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {v₂:F→F→ℕ}

theorem impossible (G:Arrangement z f A B C₀ i h l x y):False:=by
  have K:=G.node.change G.other
  have P:Pane z f A B i l x:=
    ⟨G.node,G.left,G.fst,G.bx,G.col,G.budget,h,G.sep,G.right⟩
  have P':Pane z f A C₀ i l y:=
    ⟨K,G.left,G.fst,G.byy,G.alt,G.budget,h,G.sep,G.right⟩
  have Q:Pane z f A B h l x:=
    ⟨G.node,G.right,G.snd,G.bx,G.col,G.budget,i,G.sep.symm,G.left⟩
  have Q':Pane z f A C₀ h l y:=
    ⟨K,G.right,G.snd,G.byy,G.alt,G.budget,i,G.sep.symm,G.left⟩
  have M:=must54 P P' G.diff
  have M':=must54 Q Q' G.diff
  obtain ⟨u,v,e,D⟩:=tri_build54 P M
  obtain ⟨u',v',e',D'⟩:=tri_build54 Q M'
  have F₁:=fifteen G.left D
  have F₂:=fifteen G.right D'
  have T:=same_five G.node G.sep G.fst G.snd F₁ F₂
  rw [T] at F₂
  exact conflict P M D G.sep F₂

theorem no27 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A):False:=by
  obtain ⟨_,_,_,_,G⟩:=Bower.prepare H T S
  exact impossible G

end Torus.Pencil.Arbor.Depth.Atrium
