import TorusFiveArborBranchRayForayFar
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glen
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

theorem six (H:Feasible 3 2 10 z) (T:Tint 3 2 0 z f) (X:groupSize 3 2 f B=6)
    (U:Roomy 2 1 2 z f B):PartialPrefix 3 2 2 z f B:=by
  obtain ⟨x,Y,K⟩:=Wave.present_iff.mpr (show 0<groupSize 3 2 f B by omega)
  obtain ⟨i,y,Y₁,rfl⟩:=breakdown Y
  have S:=((Canopy.blocks (k:=1) H.lip T B) i).solid Y₁ K
  have P:¬Solid 3 2 f B:=fun N=>by have :=full_size N;omega
  obtain ⟨l,I,y₀,Y₂,C⟩:=Peak.beyond_three P S
  have J:Silent 3 0 1 (child z i):=by
    apply spareChain (H.restrict i)
    intro d L
    rw [show d=0 by omega]
    exact (T.open_at H I Y₂ C).fill S
  apply Peak.gather H.lip (agree_digit T B) (gain_of_silent (f:=f ∘ put i)
      (A:=B) (H.restrict i) J).share
  · rw [full_size S];decide
  rw [full_size S]
  exact fun r R x Y C=>lt_of_le_of_lt (U r R x Y C) (by decide)

theorem row (H:Feasible 3 3 11 z) (T:Tint 3 3 1 z f)
    (M:∀o:F,matrix f 2 o B=6)
    (L:∀o:F,busy (matrix f 2) o B) (R:r≠0) (Y:Ray 3 2 z f B r):
    PartialPrefix 3 3 3 z f B:=by
  have P (o:F):Roomy 2 1 2 (child z o) (f ∘ put o) B:=by
    intro t N x X C
    have E:=Peak.limit H T N (i:=o) (A:=B) X C
    have F₁:=Peak.positive (M:=matrix f 2) (i:=o) (A:=B) (L o) N
    norm_num only [Nat.reducePow,Nat.reduceAdd] at E
    omega
  apply (Y.screen (agree_digit T B)).uniform R H (agree_digit T B)
  · intro o;rw [M];decide
  intro o
  exact stripe_whole H.lip (six (H.restrict o) (T.down H.lip o) (M o) (P o))
    (by rw [M];decide)

end Torus.Pencil.Arbor.Depth.BranchRay.Glen
