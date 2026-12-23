import TorusFiveArborBranchRayGladeEven
import TorusFiveArborBranchRayTideJoint
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glade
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

theorem narrow (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (P:0<matrix f (a+1) l B) (X:x<3^(a+1)) (E:Tint 3 (a+1) d (child z i) g)
    (J:U₀≠V₀) (D:Binary (a+1) g U₀ V₀):
    Tide.Narrow 3 d r z (put i x) (Reciprocal.row (a+1) i):=by
  obtain ⟨o,M,Y⟩:∃o:F,g x≠o ∧ ∀y<3^(a+1),g y=g x ∨ g y=o:=by
    rcases D x X with W|W
    · exact ⟨V₀,W.trans_ne J,fun y Z=>by rw [W];exact D y Z⟩
    exact ⟨U₀,W.trans_ne J.symm,fun y Z=>by rw [W];exact (D y Z).symm⟩
  refine ⟨(o-g x)/r,div_ne_zero (sub_ne_zero.mpr M.symm) R,?_⟩
  rw [Glass.slice_eq H T S I K R P X E]
  intro y V
  obtain ⟨v,W,rfl⟩:=mem_image.mp V
  obtain ⟨V,U⟩:=mem_filter.mp W
  rw [Glass.step_put]
  rcases Y v (mem_range.mp V) with Z|Z
  · rw [Z,sub_self] at U
    exact .inl ((mul_eq_zero.mp U.symm).resolve_left R)
  rw [Z] at U
  exact .inr ((eq_div_iff R).mpr (by rw [mul_comm];exact U.symm))

theorem small_cells (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (U:A≠B)
    (P:9<Reciprocal.coverage 3 4 (Reciprocal.painted 5 l f B))
    (Q:Tint 3 5 4 (child z i) g) (J:U₀≠V₀) (D:Binary 5 g U₀ V₀) (h u:F):
    27∣matrix g 4 h u:=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have E:0<matrix f 5 l B:=by
    have X:(Reciprocal.painted 5 l f B).card=matrix f 5 l B:=by
      unfold Reciprocal.painted Reciprocal.row
      rw [filter_image,card_image_of_injective _ (put_injective l)]
      rfl
    unfold Reciprocal.coverage at P
    rw [←X]
    exact (lt_of_le_of_lt (by decide:0≤9) P).trans_le card_image_le
  have X:Reciprocal.Block 3 2 4 (put i ∘ put h) z (localz z i h):=
    ((Reciprocal.Block.same 3 4 (localz z i h)).prepend
      (H.restrict i).lip).prepend H.lip
  exact Tide.colours H.free (Reciprocal.facing T S I K) R (a:=2)
    (by decide) P X rfl
    (fun x Y=>Reciprocal.row_mem.mpr ⟨put_lt i (put_lt h Y),put_cast _ _⟩)
    (Sheaf.same_row 5 i)
    (fun x Y=>narrow H T S I K R E (put_lt h Y) Q J D)
    (Q.down (H.restrict i).lip h) (by decide) u

end Torus.Pencil.Arbor.Depth.BranchRay.Glade
