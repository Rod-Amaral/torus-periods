import TorusFiveArborConfluenceConclusion
namespace Torus.Pencil.Arbor.Depth.Orchard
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
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

structure Stand (m b:ℕ) (z:ℕ→ℤ) (f:ℕ→F):Prop where
  good:Feasible 3 (m+1) (m+1+8) z
  tint:Tint 3 (m+1) m z f
  budget:Flow.Budget 3 m b (m+1) 5 z
  room:∀A:F,OpenLevels 3 m m 6 z f A

theorem root (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f):Stand 5 1 z f:=by
  refine ⟨H,T,Flow.root_budget H (b:=1) (D:=6) rfl,?_⟩
  intro A d K W
  omega

def Mixed (m:ℕ) (f:ℕ→F):Prop:=∀i A:F,¬Solid 3 m (f ∘ put i) A

theorem Mixed.away (W:Mixed (m+1) f) (i A:F):Beyond 3 (m+1) f i A:=by
  have K:=W (i+1) A
  unfold Solid at K
  push Not at K
  obtain ⟨x,X,C⟩:=K
  exact ⟨i+1,by simp,x,X,C⟩

theorem Stand.down (G:Stand (m+1) b z f) (W:Mixed (m+1) f) (i:F):
    Stand m (b+1) (child z i) (f ∘ put i):=
  ⟨G.good.restrict i,G.tint.down G.good.lip i,G.budget.down G.good (prefix_tint G.tint) i,
    fun A=>(G.room A).step G.good G.tint (W.away i A)⟩

theorem Mixed.upper (W:Mixed m f) (i A:F):matrix f m i A<3^m:=by
  by_contra! L
  exact W _ _ (Groups.enough L)

theorem grown (W:∀i:F,Mixed m (f ∘ put i)):Mixed (m+1) f:=by
  intro i A S
  exact W i 0 A (fun x X=>S _ (put_lt 0 X))

end Torus.Pencil.Arbor.Depth.Orchard
