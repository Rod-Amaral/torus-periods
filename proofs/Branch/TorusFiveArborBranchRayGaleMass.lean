import TorusFiveArborBranchRayGaleMaximum
import TorusFiveArborBranchRayWakeJoint
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gale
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

theorem mass (H:Feasible 3 (b+2) n z) (T:Tint 3 (b+2) (d+1) z f)
    (S:Solid 3 (b+1) (f ∘ put i) A) (I:i≠l) (U:A≠B)
    (P:3^a<matrix f (b+1) l B)
    (Q:Tint 3 (b+1) (d+1) (child z i) g) (J:U₀≠V₀)
    (D:Binary (b+1) g U₀ V₀) (h u:F):
    3^a∣matrix g b h u:=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have E:0<matrix f (b+1) l B:=lt_trans (by positivity) P
  have Y:(Reciprocal.painted (b+1) l f B).card=matrix f (b+1) l B:=by
    unfold Reciprocal.painted Reciprocal.row
    rw [filter_image,card_image_of_injective _ (put_injective l)]
    rfl
  have X:Reciprocal.Block 3 2 b (put i ∘ put h) z (localz z i h):=
    ((Reciprocal.Block.same 3 b (localz z i h)).prepend
      (Lip.sub H.lip i)).prepend H.lip
  apply Wake.colours H.free (Reciprocal.facing T S I K) R (by rw [Y];exact P) X (by omega)
    (fun x Y=>Reciprocal.row_mem.mpr ⟨put_lt i (put_lt h Y),put_cast _ _⟩)
    (Sheaf.same_row (b+1) i) _ (Q.down (Lip.sub H.lip i) h) (by omega) u
  intro x A₁
  obtain ⟨y,Z,rfl⟩:=mem_image.mp A₁
  exact Glade.narrow H T S I K R E (mem_range.mp Z) Q J D

end Torus.Pencil.Arbor.Depth.BranchRay.Gale
