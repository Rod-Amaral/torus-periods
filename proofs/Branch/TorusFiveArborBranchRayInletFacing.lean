import TorusFiveArborBranchRayInletCards
namespace Torus.Pencil.Arbor.Depth.BranchRay.Inlet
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
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Horizon

theorem facing (G:Layer 3 3 6 z f) (W:∀u:F,Beyond 3 3 f i u):
    Layer 2 4 6 (child z i) (f ∘ put i):=
  ⟨G.good.restrict i,G.tint.down G.good.lip i,G.budget.down G.good (prefix_tint G.tint) i,
    fun u=>(G.room u).step G.good G.tint (W u),rfl⟩

theorem port (G:Layer 3 3 6 z f) (W:∀u:F,Beyond 3 3 f i u) (A:F):
    Landing.Port (child z i) (f ∘ put i) A (A+1):=by
  have J:=facing G W
  refine ⟨J.good,J.tint,by simp,J.room A,?_⟩
  obtain ⟨l,L,y,Y,K⟩:=W A
  let r:=(A-f (put l y))/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr K.symm) (sub_ne_zero.mpr L.symm)
  exact ⟨r,R,Landing.draw G.good G.tint R L Y (div_mul_cancel₀ _ (sub_ne_zero.mpr L.symm)).symm⟩

theorem crowded (G:Layer 3 3 6 z f) (W:∀u:F,Beyond 3 3 f i u)
    (Q:∀u:F,Packed (f ∘ put i) u) (Y:∀u:F,matrix f 3 i u≤9 ∨ matrix f 3 i u=18):False:=by
  have V:=facing G W
  have M:Orchard.Mixed 2 (f ∘ put i):=by
    intro l A S
    have D:=Landing.twentyone (port G W A) S
    change 21≤matrix f 3 i A at D
    have :=Y A
    omega
  obtain ⟨u,D⟩:=deck_many V.good V.tint Q 0
  have E:matrix (f ∘ put i) 2 0 u=6:=by
    rcases (Q u).row 0 with P|P|P|P
    · omega
    · omega
    · exact P
    exact (M 0 u (Groups.enough P.ge)).elim
  obtain ⟨o,S⟩:=(Q u).live (i:=0) (by omega)
  have K:=Porch.six V M (i:=0) (A:=u) (o:=o) S E
  have N:=K.low
  have Z:=K.high
  rw [←matrix_sum] at N Z
  have X:=Y u
  unfold matrix at X
  norm_num only [Nat.reduceAdd] at *
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
