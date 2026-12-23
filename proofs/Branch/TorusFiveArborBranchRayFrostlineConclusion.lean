import TorusFiveArborBranchRayFrostlineCrush
import TorusFiveArborPorchConclusion
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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

theorem no_six (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f) (i:F):NoSix (f ∘ put i):=by
  intro h A o K S
  have E:=Porch.six (G.down W i) (Landing.per81 G W i) (i:=h) (A:=A) (o:=o) S K
  exact six_false ⟨G,W,S,E.active⟩ K E

theorem clear (G:Layer 3 3 6 z f) (W:Orchard.Mixed 3 f)
    (i h:F) (Y:∃A o:F,3≤matrix ((f ∘ put i) ∘ put h) 1 o A):False:=by
  have Z:=Landing.per81 G W i
  have P:=G.down W i
  obtain ⟨A,o,S,M⟩:=(Caravan.get_nine P Z h).2.2.2 Y
  rw [Caravan.sum_nine] at M
  have Q:=no_six G W i
  rcases M with ⟨K,_⟩|⟨K,M⟩
  · exact Q h A o K S
  have E:=Porch.five P Z (i:=h) (A:=A) (o:=o) S K Q M
  exact five_false ⟨G,W,S,E.active⟩ K E Q

theorem no_trio (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f):¬ConstantClass 6 5 f:=by
  intro Q
  obtain ⟨i,Q⟩:=slice_down Q
  obtain ⟨l,Q⟩:=slice_down Q
  obtain ⟨h,Q⟩:=slice_down Q
  obtain ⟨u,Q⟩:=slice_down Q
  obtain ⟨o,x,_,Q⟩:=slice_down Q
  let g:=((((f ∘ put i) ∘ put l) ∘ put h) ∘ put u) ∘ put o
  have S:Solid 3 1 g (g x):=fun y Y=>Q y Y (by simp)
  exact clear (Shoal.site81 H T i l) (fun _ _ W=>Atrium.no27 H T W) h u
    ⟨g x,o,(full_size S).ge⟩

theorem impossible (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f):False:=
  no_trio H T (Rime.solid729 H T)

theorem no_five (H:Feasible 3 6 14 z) (P:Prefix 3 6 5 z):False:=by
  obtain ⟨f,T⟩:=P.tint
  exact impossible H T

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
