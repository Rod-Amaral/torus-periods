import TorusFiveArborBranchRayThicketHigh
import TorusFiveArborSpireHeight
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

def Blocks (m d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F) (κ:F→F):Prop:=
  ∀i:F,∀x<3^m,f (put i x)=A→tint 3 d z (put i x)=κ i

def slopeAt (κ:F→F) (i l:F):F:=(κ l-κ i)/(l-i)

theorem slopeAt.eq (I:i≠l):slopeAt κ i l=r ↔ κ l=κ i+r*(l-i):=by
  rw [slopeAt,div_eq_iff (sub_ne_zero.mpr I.symm),sub_eq_iff_eq_add',eq_comm]

theorem slopeAt.swap (κ:F→F) (i l:F):slopeAt κ i l=slopeAt κ l i:=by
  unfold slopeAt
  rw [←neg_sub (κ i),←neg_sub i l,neg_div_neg_eq]

def amount (v w:ℕ) (α β r:F):ℕ:=(if α=r then v else 0)+(if β=r then w else 0)

theorem Blocks.bin (G:Blocks m d z f A κ) (I:i≠l) (r:F):
    Orchard.bins m f (tint 3 d z) A l (κ i+r*(l-i))=
    if slopeAt κ i l=r then matrix f m l A else 0:=by
  simp only [slopeAt.eq I]
  unfold Orchard.bins matrix groupSize
  split
  next R=>
    congr 1
    ext x
    simp only [mem_filter,mem_range,Function.comp_apply]
    exact ⟨fun M=>⟨M.1,M.2.1⟩,fun M=>⟨M.1,M.2,(G _ _ M.1 M.2).trans R⟩⟩
  next R=>
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro x X
    obtain ⟨U,C,E⟩:=mem_filter.mp X
    exact R ((G _ _ (mem_range.mp U) C).symm.trans E)

theorem Blocks.ray (G:Blocks m d z f A κ) (P:PartialPrefix 3 (m+1) d z f A)
    (I:i≠l) (J:i≠h) (K:l≠h) (X:x<3^m) (C:f (put i x)=A) (r:F):
    amount (matrix f m l A) (matrix f m h A) (slopeAt κ i l) (slopeAt κ i h) r≤
      cross m d r z i x:=by
  have E:=Orchard.cross_bins P X C (G _ _ X C) r
  rw [rays_ext _ I J K,G.bin I,G.bin J] at E
  exact E

theorem Blocks.bill (G:Blocks m d z f A κ) (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A)
    (I:i≠l) (J:i≠h) (K:l≠h) (X:x<3^m) (C:f (put i x)=A) (r:F):
    amount (matrix f m l A) (matrix f m h A) (slopeAt κ i l) (slopeAt κ i h) r+
      3*Flow.toll 3 m (child z i) x d r≤Flow.toll 3 (m+1) z (put i x) d r:=by
  have :=G.ray P I J K X C r
  have :=gap_branch H i m d x r
  unfold Flow.toll
  rw [load_step H]
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
