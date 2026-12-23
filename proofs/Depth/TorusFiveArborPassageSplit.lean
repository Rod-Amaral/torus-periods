import TorusFiveArborPassageUniform
namespace Torus.Pencil.Arbor.Depth.Passage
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

open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
set_option maxHeartbeats 2100000
open Torus.Pencil.Arbor.Depth.BranchRay.Foray

theorem several (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (Q:Tint 3 5 4 (child z i) g)
    (O:OpenTips 4 g):
    (∀B:F,Fit 4 5 (child z i) g B) ∧
    ∃U V W:F,U≠V ∧ U≠W ∧ V≠W ∧
      81<groupSize 3 5 g U ∧ 81<groupSize 3 5 g V ∧ groupSize 3 5 g W≤27:=by
  obtain ⟨D,G⟩:=ready243 (H.restrict i) Q O
  have K:=G.model.scale
  have L (B:F):D.win B<3^4:=by
    by_contra! R
    have X:=le_antisymm (G.most B) R
    exact uniform H T S Q O (B:=B) (by rw [G.model.count,K.one X,X];decide)
  refine ⟨fun B=>G.fit B (L B),?_⟩
  obtain ⟨W,Y⟩:∃W:F,D.win W=0:=by
    by_contra! R
    exact R 2 (K.few 0 1 2 (by decide) (by decide) (by decide)
      (Nat.pos_of_ne_zero (R _)) (Nat.pos_of_ne_zero (R _))).1
  let U:=W+1
  let V:=W-1
  have I:U≠V:=(show ∀W:F,W+1≠W-1 by decide) W
  have J:U≠W:=by simp [U]
  have Z:V≠W:=by simp [V]
  have M:=K.mass
  rw [Braid.row _ I J Z,Y] at M
  have P:0<D.win U:=by have:=L V;omega
  have E:0<D.win V:=by have:=L U;omega
  have R:=(K.few _ _ _ I J Z P E).2
  refine ⟨U,V,W,I,J,Z,?_⟩
  rw [G.model.count,G.model.count,G.model.count,Y]
  exact ⟨G.above _ P,G.above _ E,by norm_num at R;omega⟩

end Torus.Pencil.Arbor.Depth.Passage
