import TorusFiveArborBranchRayFrostOuter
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


def Fixed (m d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A h B:F):Prop:=
  ∀x<3^m,f (put h x)=A→tint 3 d z (put h x)=B

theorem Fixed.sum (G:Fixed m d z f A h B):
    Orchard.bins m f (tint 3 d z) A h B=matrix f m h A:=by
  unfold Orchard.bins matrix groupSize
  congr 1
  ext x
  simp only [mem_filter,mem_range,Function.comp_apply]
  exact ⟨fun M=>⟨M.1,M.2.1⟩,fun M=>⟨M.1,M.2,G _ M.1 M.2⟩⟩

theorem impact (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A)
    (I:i≠h) (J:i≠l) (K:h≠l)
    (X:x<3^m) (E:f (put i x)=A) (D:tint 3 d z (put i x)=C) (r:F):
    Orchard.bins m f (tint 3 d z) A h (C+r*(h-i))+
    Orchard.bins m f (tint 3 d z) A l (C+r*(l-i))≤load (m+1) d r z (put i x):=by
  have U:=Orchard.cross_bins P X E D r
  rw [rays_ext _ I J K] at U
  rw [load_step H]
  exact U.trans (Nat.le_add_right _ _)

theorem Fixed.hit (G:Fixed m d z f A h B)
    (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A) (I:i≠h)
    (X:x<3^m) (E:f (put i x)=A) (D:tint 3 d z (put i x)=C)
    (U:B=C+r*(h-i)):matrix f m h A≤load (m+1) d r z (put i x):=by
  obtain ⟨l,J,K⟩:=Torus.Pencil.Trio.other I
  have L:=impact H P I K.symm J.symm X E D r
  rw [←U,G.sum] at L
  omega

theorem together (m:ℕ) (f g:ℕ→F) (A l C:F) (R:r≠0)
    (Y:¬∃y<3^m,f (put l y)=A ∧ g (put l y)=C):
    Orchard.bins m f g A l (C+r)+Orchard.bins m f g A l (C-r)=matrix f m l A:=by
  have W:Orchard.bins m f g A l C=0:=by
    unfold Orchard.bins
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    intro x X
    obtain ⟨X,E⟩:=mem_filter.mp X
    exact Y ⟨x,mem_range.mp X,E⟩
  have I:C≠C+r:=by simp [R]
  have J:C≠C-r:=Ne.symm (by simp [R])
  have K:C+r≠C-r:=(show ∀C r:F,r≠0→C+r≠C-r by decide) C r R
  have V:=Orchard.bin_total m f g A l
  rw [Braid.row _ I J K,W,zero_add] at V
  exact V

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
