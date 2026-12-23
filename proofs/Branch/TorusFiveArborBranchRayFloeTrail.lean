import TorusFiveArborBranchRayFloeCopse
namespace Torus.Pencil.Arbor.Depth.BranchRay.Floe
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



structure Trail (m:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B C:F) : Prop extends Copse m z f A B C where
  wind:Tempest (m+2) 6 z f A
  rich:Rich (m+3) (m+2) 6 z f A

theorem Copse.path (G:Copse 3 z f A B C):Trail 3 z f A B C:=
  ⟨G,G.root,by intro d U V;omega⟩

theorem Trail.down (G:Trail (m+1) z f A B C) (i:F):
    Trail m (child z i) (f ∘ put i) A B C:=by
  refine ⟨G.toCopse.down i,G.wind.down G.good G.color G.ne ?_ i,?_⟩
  · intro l
    have :=(G.toCopse.down l).swap.range
    unfold matrix
    change 10*3^(m+3)≤27*groupSize 3 (m+3) (f ∘ put l) B
    rw [pow_add]
    norm_num only [Nat.reducePow]
    omega
  apply split_down G.rich G.good G.color G.ne
  intro l _
  have :=(G.toCopse.down l).swap.range
  change 3^(m+2)<groupSize 3 (m+3) (f ∘ put l) B
  rw [pow_add]
  have :=Nat.pow_pos (by decide:0<3) (n:=m)
  norm_num only [Nat.reducePow] at *
  omega

theorem Trail.price (G:Trail 0 z f A B C) (U:14≤groupSize 3 3 f A):
    Spire.Pressure 3 6 29 z f A:=by
  obtain ⟨_,P,W⟩:=G.ledger
  exact peak_twentyseven G.openTips G.good G.color G.wind.all G.rich G.ne G.left G.right P W U


theorem Trail.expensive (G:Trail 0 z f A B C) (U:14≤groupSize 3 3 f A):
    Spire.Pressure 3 6 (groupSize 3 3 f A+15) z f A:=by
  have P:PartialPrefix 3 3 6 z f A:=(G.price U).agree
  obtain ⟨i,_,I⟩:=highest f A 2
  norm_num only [Nat.reduceAdd] at I
  have L:5≤matrix f 2 i A:=by omega
  have W:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A:=by
    intro x X K y Y E
    have :=P _ (put_lt i X) K _ (put_lt i Y) E
    rw [dy G.good.lip,show 6=5+1 by rfl,pow_succ'] at this
    exact (pow_dvd_pow _ (show 3≤5 by decide)).trans
      ((mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp this)
  have V:=late_nine G.wind.all G.good.lip (by decide)
    (show 4≤matrix f 2 i A by omega) W
  obtain ⟨x,X,D,E⟩:=price_seven (b:=1) (G.good.restrict i) (G.openTips.down i) V L
  have S:=Groups.price_step G.good.lip P (i:=i) X D 1
  have R:groupSize 3 2 (f ∘ put i) A≤6:=(G.openTips.down i).bound A
  exact ⟨P,_,put_lt i X,D,by norm_num only [Nat.reduceAdd] at S;omega⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Floe
