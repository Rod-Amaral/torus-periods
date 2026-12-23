import TorusFiveArborBranchRayFrostRows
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


open Confluence

theorem Blocks.tint (G:Blocks m d z f A κ) (I:i≠l):
    matrix (mark d z f A (κ i)) m l 0=
    if slopeAt κ i l=0 then matrix f m l A else 0:=by
  simp only [slopeAt.eq I,zero_mul,add_zero]
  unfold matrix groupSize
  split
  next R=>
    congr 1
    ext x
    simp only [mem_filter,mem_range,Function.comp_apply,Confluence.marked]
    exact ⟨fun M=>⟨M.1,M.2.1⟩,fun M=>⟨M.1,M.2,(G _ _ M.1 M.2).trans R⟩⟩
  next R=>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro x X
    obtain ⟨U,C⟩:=mem_filter.mp X
    obtain ⟨C,E⟩:=(Confluence.marked z f _ d A (κ i)).mp C
    exact R ((G _ _ (mem_range.mp U) C).symm.trans E)

theorem Blocks.tail (G:Blocks m d z f A κ) (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A)
    (I:i≠l) (J:i≠h) (K:l≠h) (X:x<3^m) (C:f (put i x)=A) (b:ℕ):
    amount (matrix f m l A) (matrix f m h A) (slopeAt κ i l) (slopeAt κ i h) 0+
      3*need m b (d+1) (child z i) x≤need (m+1) b (d+1) z (put i x):=by
  have E:mark d z f A (κ i) (put i x)=0:=(Confluence.marked _ _ _ _ _ _).mpr ⟨C,G _ _ X C⟩
  have L:=Groups.price_step H (nested P (κ i)) X E b
  rw [sizes,Braid.row _ I J K] at L
  have E₁:=G.tint I
  have E₂:=G.tint J
  unfold amount matrix at *
  omega

theorem stable_toll (Y:y<3^m) (Q:(3:ℤ)^d∣z y-z x) (r:F):
    Flow.toll 3 m z y d r≤Flow.toll 3 m z x d r:=by
  have U:=toll_ge Y Q r
  let w:=Flow.toll 3 m z x d r-load m d r z y
  have G:gap m d r z y≤w:=by
    apply gap_le
    intro v V K
    have X:(3:ℤ)^d∣z v-z x:=by simpa using dvd_add K Q
    have :=toll_ge V X r
    unfold w
    omega
  change load m d r z y+_≤_
  unfold w at G
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
