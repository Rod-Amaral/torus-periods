import TorusFiveArborJettyDepth
namespace Torus.Pencil.Arbor.Depth.Jetty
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

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard

structure Layer (m b D:ℕ) (z:ℕ→ℤ) (f:ℕ→F):Prop where
  good:Feasible 3 (m+1) (m+1+(D+2)) z
  tint:Tint 3 (m+1) m z f
  budget:Flow.Budget 3 m b (m+1) 5 z
  room:∀A:F,OpenLevels 3 m m D z f A
  join:b+m=D

theorem plant (H:Feasible 3 (m+1) (2*(m+1)+2) z)
    (T:Tint 3 (m+1) m z f):Layer m 1 (m+1) z f:=by
  refine ⟨by rwa [show m+1+(m+1+2)=2*(m+1)+2 by omega],T,
    Flow.root_budget H (b:=1) (D:=m+1) (by omega),?_,by omega⟩
  intro A d K W
  omega

theorem Layer.down (G:Layer (m+1) b D z f) (W:Orchard.Mixed (m+1) f) (i:F):
    Layer m (b+1) D (child z i) (f ∘ put i):=by
  have H:=G.good
  rw [show m+1+1+(D+2)=m+1+(D+2)+1 by omega] at H
  exact ⟨H.restrict i,G.tint.down H.lip i,G.budget.down H (prefix_tint G.tint) i,
    fun A=>(G.room A).step H G.tint (W.away i A),by have:=G.join;omega⟩

theorem Layer.mono (G:Layer 1 b D z f) (U:groupSize 3 2 f A<9)
    (Q:3≤groupSize 3 1 (f ∘ put i) A):Prefix 3 1 D (child z i):=by
  have S:Solid 3 1 (f ∘ put i) A:=enough Q
  have O:Beyond 3 1 f i A:=by
    by_contra P
    unfold Beyond at P
    push Not at P
    have V:Solid 3 2 f A:=by
      intro y Y
      obtain ⟨l,x,X,rfl⟩:=breakdown Y
      by_cases W:l=i
      · subst l;exact S _ X
      exact P l W x X
    exact U.ne (full_size V)
  have L:=(G.room A).step G.good G.tint O
  have T:=G.tint.down G.good.lip i
  have E:Prefix 3 1 1 (child z i):=
    fun x X y Y=>(T.diff X Y).mp ((S x X).trans (S y Y).symm)
  have H:=G.good.restrict i
  have V:Quiet 3 1 (child z i):=all_quiet H.lip E.flat (fun _=>zero_quiet 3 _)
  have Z:Silent 3 0 D (child z i):=by
    apply spareChain H
    intro d D₁
    by_cases J:d=0
    · subst d
      refine ⟨1,one_ne_zero,fun x X=>?_⟩
      rw [V x X 1 (mem_units.mpr one_ne_zero)]
      decide
    exact (L d (by omega) D₁).fill S
  intro x X y Y
  exact Z.decide_more (by decide) H 0 x X y Y (by simp)

end Torus.Pencil.Arbor.Depth.Jetty
