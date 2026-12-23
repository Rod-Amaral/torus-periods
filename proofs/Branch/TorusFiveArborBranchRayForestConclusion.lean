import TorusFiveArborBranchRayForestOuter
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forest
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

theorem Panel5.clear (G:Panel5 z f):¬ConstantClass 5 3 f:=by
  intro Q
  obtain ⟨i,Q⟩:=slice_down Q
  obtain ⟨l,Q⟩:=slice_down Q
  obtain ⟨o,x,_,Q⟩:=slice_down Q
  let g:=((f ∘ put i) ∘ put l) ∘ put o
  have S:Spot (f ∘ put i) l (g x):=⟨o,fun y Y=>Q y Y (by simp)⟩
  obtain ⟨A,B,C,P⟩:=(G.stage i).pattern (G.mixed i) S
  exact G.impossible P

theorem promote (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (Q:ConstantClass 5 3 (f ∘ put i)):ConstantClass 5 2 (f ∘ put i):=by
  by_contra N
  have W:∀l:F,Orchard.Mixed 3 ((f ∘ put i) ∘ put l):=by
    intro l o A S
    have V:ConstantClass 3 0 (((f ∘ put i) ∘ put l) ∘ put o):=
      ⟨0,by decide,fun y Y _=>(S y Y).trans (S _ (by decide)).symm⟩
    exact N V.up.up
  have K:Flow.Budget 3 5 2 5 7 z:=Flow.root_budget H rfl
  have G:Panel5 (child z i) (f ∘ put i):=
    ⟨H.restrict i,T.down H.lip i,K.down H (prefix_tint T) i,W⟩
  exact G.clear Q

/-- At height exponent 14 for 729 inputs, four initial common trits
    force a whole class of size 27 agreeing on the next trit. -/
theorem solid27 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f):ConstantClass 6 3 f:=by
  obtain ⟨i,Q⟩:=slice_down (Fjord.solid729 H T)
  exact (promote H T Q).up

end Torus.Pencil.Arbor.Depth.BranchRay.Forest
