import TorusFiveArborBranchRayFernCascade
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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


theorem island:Ready 3:=by
  apply board.up
  intro z n f L H T Q G i A B O J W U
  have K:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have P:=G.apart H T O J W U
  have E:PartialPrefix 3 3 4 (child z i) (f ∘ put i) A:=by
    apply (Q.down i).eighteen (H.restrict i) (T.down H.lip i) P.full
    intro r R x X C
    have :=G.exposure H T O J W U R X C
    norm_num at this ⊢
    omega
  have V (l:F) (I:i≠l):PartialPrefix 3 3 4 (child z l) (f ∘ put l) B:=by
    apply (Q.down l).across (H.restrict l) (T.down H.lip l) (P.off _ I) O (P.broad _ I)
    exact fun _ R _ X C=>P.thin H T I R X C
  apply Fit.join (H.restrict i).lip
  intro h
  have D:=descend (H.restrict i).lip E h
  have M:=((Q.down i).down h).span ((Q.down i).level P.full h)
  have S:Reciprocal.Block 3 1 2 (put h) (child z i) (child (child z i) h):=
    (Reciprocal.Block.same 3 2 (child (child z i) h)).prepend (H.restrict i).lip
  have F₁:=cascade M D (fun _ R _ X C=>P.relay H T Q V S R X C)
  exact fun _ X C _ Y P _=>F₁ _ X C _ Y P

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
