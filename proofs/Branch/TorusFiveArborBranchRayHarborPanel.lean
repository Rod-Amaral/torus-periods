import TorusFiveArborBranchRayHarborDouble
namespace Torus.Pencil.Arbor.Depth.BranchRay.Harbor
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
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal

structure Panel (z:ℕ→ℤ) (f:ℕ→F) (A B C:F):Prop where
  grid:Cup 3 3 3 7 z f
  lock:PartialPrefix 3 5 5 z f A
  ab:A≠B
  ac:A≠C
  bc:B≠C
  binary:∀i:F,matrix f 4 i C=0
  core:∃i o:F,Solid 3 3 ((f ∘ put i) ∘ put o) A

theorem Panel.sum (P:Panel z f A B C) (i:F):matrix f 4 i A+matrix f 4 i B=81:=by
  have K:=Ferry.total f 4 i P.ab P.ac P.bc
  rw [P.binary] at K
  omega

theorem Panel.ceiling (P:Panel z f A B C) (i:F):matrix f 4 i B≤27:=by
  obtain ⟨l,o,S⟩:=P.core
  by_cases I:l=i
  · subst l
    exact (Harbor.low (P.grid.down i) (down P.grid.good.lip P.lock i) S P.ab).trans (by decide)
  exact Harbor.bound P.grid P.lock S I P.ab

theorem Panel.mixed (P:Panel z f A B C) (Y:9<matrix f 4 i B):
    Orchard.Mixed 3 (f ∘ put i):=by
  intro o U Q
  obtain ⟨l,h,S⟩:=P.core
  have W:=Foray.same P.grid (by decide) S Q
  subst U
  exact Y.not_ge (Harbor.low (P.grid.down i) (down P.grid.good.lip P.lock i) Q P.ab)

theorem Panel.stage (P:Panel z f A B C) (i:F):Ferry.Stage (child z i) (f ∘ put i):=
  ⟨(P.grid.down i).good,(P.grid.down i).tint,(P.grid.down i).budget⟩

theorem Panel.peak (P:Panel z f A B C) (Y:9<matrix f 4 i B) (o:F):
    matrix (f ∘ put i) 3 o A=18:=by
  have L:=P.mixed Y
  have V:=P.stage i
  have U:groupSize 3 4 (f ∘ put i) A≥54:=by
    change 54≤matrix f 4 i A
    have :=P.sum i
    have :=P.ceiling i
    omega
  rw [matrix_sum,sumcol] at U
  have :=V.all18 L 0 A
  have :=V.all18 L 1 A
  have :=V.all18 L 2 A
  rcases Torus.Pencil.Trio.cases3 o with rfl|rfl|rfl <;>omega

theorem Panel.major (P:Panel z f A B C) (Y:9<matrix f 4 i B):matrix f 4 i A=54:=by
  unfold matrix
  rw [matrix_sum,sumcol,P.peak Y,P.peak Y,P.peak Y]

theorem Panel.plane (P:Panel z f A B C) (Y:9<matrix f 4 i B):
    Plane 1 2 12 (child z i) (f ∘ put i):=by
  have V:=P.stage i
  refine ⟨V.good,V.tint,?_⟩
  intro D
  obtain ⟨l,D⟩:=slice_down D
  obtain ⟨t,x,X,K⟩:=slice_down D
  have S:Spot (f ∘ put i) l (f (put i (put l (put t x)))):=⟨t,fun y Z=>K _ Z (by simp)⟩
  have N:=P.peak Y l
  obtain ⟨U,_,R⟩:=V.lead (P.mixed Y) S
  by_cases W:A=U
  · subst U;omega
  obtain ⟨D,F₁,F₂⟩:=Torus.Pencil.Trio.other W
  have :=Ferry.total (f ∘ put i) 3 l W F₂.symm F₁.symm
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Harbor
