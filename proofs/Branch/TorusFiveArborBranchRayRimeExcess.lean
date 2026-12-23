import TorusFiveArborBranchRayIceUniform
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rime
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

open Confluence

theorem ray_total (m:ℕ) (f g:ℕ→F) (A i B:F):
    let R:=rays (Orchard.bins m f g A) i B
    R 0+R 1+R 2+matrix f m i A=groupSize 3 (m+1) f A:=by
  dsimp only [Matrix.rays]
  rw [Duet.sizes,Braid.row _ (by simp:i≠i+1) ((show ∀i:F,i≠i-1 by decide) i)
    ((show ∀i:F,i+1≠i-1 by decide) i)]
  have U:=Orchard.bin_total m f g A (i+1)
  have V:=Orchard.bin_total m f g A (i-1)
  rw [Braid.row _ ((show ∀B:F,B≠B+1 by decide) B) ((show ∀B:F,B≠B+2 by decide) B)
    ((show ∀B:F,B+1≠B+2 by decide) B)] at U
  rw [Braid.row _ ((show ∀B:F,B≠B-1 by decide) B) ((show ∀B:F,B≠B-2 by decide) B)
    ((show ∀B:F,B-1≠B-2 by decide) B)] at V
  unfold matrix
  simp only [add_zero,sub_zero]
  omega

theorem ray_advance (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A)
    (X:x<3^m) (C:f (put i x)=A) (D:tint 3 d z (put i x)=B) (r:F):
    rays (Orchard.bins m f (tint 3 d z) A) i B r+
      3*Flow.toll 3 m (child z i) x d r≤Flow.toll 3 (m+1) z (put i x) d r:=by
  have :=Orchard.cross_bins P X C D r
  have :=gap_branch H i m d x r
  unfold Flow.toll
  rw [load_step H]
  omega

theorem ray_tail (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A)
    (X:x<3^m) (C:f (put i x)=A) (D:tint 3 d z (put i x)=B) (b:ℕ):
    rays (Orchard.bins m f (tint 3 d z) A) i B 0+
      3*need m b (d+1) (child z i) x≤need (m+1) b (d+1) z (put i x):=by
  have E:mark d z f A B (put i x)=0:=(Confluence.marked _ _ _ _ _ _).mpr ⟨C,D⟩
  have L:=Groups.price_step H (nested P B) X E b
  rw [Duet.sizes,Braid.row _ (by simp:i≠i+1) ((show ∀i:F,i≠i-1 by decide) i)
    ((show ∀i:F,i+1≠i-1 by decide) i)] at L
  simp only [Matrix.rays,add_zero,sub_zero]
  simpa only [Orchard.bins,groupSize,Function.comp_apply,Confluence.marked,add_assoc,
    add_le_add_iff_left] using L

theorem price_eq (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A)
    (X:x<3^m) (C:f (put i x)=A) (D:tint 3 d z (put i x)=B)
    (J:matrix f m i A+need (m+1) (b+1) d z (put i x)≤
      groupSize 3 (m+1) f A+3*need m (b+1) d (child z i) x) (R:r≠0):
    Flow.toll 3 (m+1) z (put i x) d r=rays (Orchard.bins m f (tint 3 d z) A) i B r+
      3*Flow.toll 3 m (child z i) x d r:=by
  have E:=ray_total m f (tint 3 d z) A i B
  have E₀:=ray_tail H P X C D b
  have E₁:=ray_advance H P X C D 1
  have E₂:=ray_advance H P X C D 2
  rw [flow_parts,flow_parts m] at J
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;> omega

end Torus.Pencil.Arbor.Depth.BranchRay.Rime
