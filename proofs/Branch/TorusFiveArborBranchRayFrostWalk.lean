import TorusFiveArborBranchRayFrostGrove
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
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


structure Path (m:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B C:F) : Prop extends Grove m z f A B C where
  wind:Wind (m+2) 6 z f A
  rich:Rich (m+3) (m+2) 6 z f A

theorem Grove.path (G:Grove 3 z f A B C):Path 3 z f A B C:=
  ⟨G,G.root,by intro d U V;omega⟩

theorem Path.down (G:Path (m+1) z f A B C) (i:F):
    Path m (child z i) (f ∘ put i) A B C:=by
  refine ⟨G.toGrove.down i,G.wind.down G.good G.color G.ne ?_ i,?_⟩
  · intro l
    have :=(G.toGrove.down l).swap.range
    unfold matrix
    change 4*3^(m+3)≤9*groupSize 3 (m+3) (f ∘ put l) B
    rw [pow_add]
    norm_num only [Nat.reducePow]
    omega
  cases m with
  | zero=>
    apply different G.rich G.good G.color G.ne
    · have :=(G.toGrove.down i).range
      norm_num at this ⊢
      omega
    intro l _ j
    have :=(G.toGrove.down l).swap.range
    have :=((G.openTips.down l).down j).bound B
    unfold matrix
    norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at *
    omega
  | succ m=>
    apply G.rich.down G.good G.color G.ne
    · have :=(G.toGrove.down i).range
      change 3^(m+3)<groupSize 3 (m+1+3) (f ∘ put i) A
      rw [pow_add] at this
      rw [pow_add]
      have :=Nat.pow_pos (by decide:0<3) (n:=m)
      norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at *
      omega
    intro l _ j
    have :=((G.toGrove.down l).down j).swap.range
    change 3^(m+2)≤groupSize 3 (m+3) ((f ∘ put l) ∘ put j) B
    rw [pow_add]
    norm_num only [Nat.reduceAdd,Nat.reducePow] at *
    omega

theorem Path.price (G:Path 0 z f A B C) (U:14≤groupSize 3 3 f A):
    Spire.Pressure 3 6 29 z f A:=by
  obtain ⟨_,P,W⟩:=G.ledger
  exact peak_twentyseven G.openTips G.good G.color G.wind G.rich G.ne G.left G.right P W U

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
