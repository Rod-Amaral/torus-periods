import TorusFiveArborBranchRayGulfPressure
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gulf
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate

theorem raise9 (G:Curtain 0 10 4 z f)
    (Q:groupSize 3 1 f A=2) (M:Roomy 2 3 2 z f A) (V:Fit 0 3 z f A):
    Fit 0 4 z f A:=by
  have P:Curtain 0 10 3 z f:=
    ⟨G.grid,fun B d D L=>G.room B d D (by omega),fun B d D L=>G.screen B d D (by omega)⟩
  have K:=P.gain (by decide) Q V
  have D:0<groupSize 3 2 f A:=by rw [G.grid.full,Q];decide
  obtain ⟨x,X,C⟩:=Wave.present_iff.mpr D
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  have S:=((Canopy.blocks (k:=1) G.grid.good.lip G.grid.tint A) i).solid U C
  have E:PartialPrefix 3 2 4 z f A:=by
    apply Peak.gather G.grid.good.lip K.share ((K.2 i).share)
    · rw [full_size S];decide
    rw [full_size S]
    exact fun r R x X C=>lt_of_le_of_lt (M r R x X C) (by decide)
  intro x X C y Y D _
  exact E x (by omega) C y (by omega) D

theorem settle (G:Curtain 2 12 4 z f)
    (Q:groupSize 3 3 f A=18) (M:Roomy 4 3 26 z f A):
    ∃l:F,PartialPrefix 3 3 4 (child z l) (f ∘ put l) A ∧
      ∃x<3^3,f (put l x)=A ∧ 48≤need 3 3 4 (child z l) x:=by
  have U:=G.grid
  obtain ⟨l,X,V⟩:=active U Q
  have D:Fit 1 2 (child z l) (f ∘ put l) A:=fun _ Y C _ Z B _=>V _ Y C _ Z B
  have E:=D.raise (fun _ R _ Y C=>capped (U.beam (by decide)) U.low X R Y C)
  have L:groupSize 3 2 (f ∘ put l) A=6:=U.tips.level Q l
  refine ⟨l,price27 (G.down l) L (Fit.join (U.good.restrict l).lip ?_)⟩
  intro o
  have Y:groupSize 3 1 ((f ∘ put l) ∘ put o) A=2:=(U.tips.down l).level L o
  have B:=(M.down U.good.lip (v:=8) (by decide) l).down (U.good.restrict l).lip (v:=2) (by decide) o
  exact raise9 ((G.down l).down o) Y B (subfit (U.good.restrict l).lip E o)

end Torus.Pencil.Arbor.Depth.BranchRay.Gulf
