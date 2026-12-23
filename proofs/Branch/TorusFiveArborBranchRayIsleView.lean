import TorusFiveArborBranchRayIsleJoint
namespace Torus.Pencil.Arbor.Depth.BranchRay.Isle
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
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Horizon
open Torus.Pencil.Arbor.Depth.BranchRay.Inlet

theorem narrow (H:Feasible 3 (b+2) n z) (T:Tint 3 (b+2) d z f)
    (S:Solid 3 (b+1) (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (P:0<matrix f (b+1) l B) (X:x<3^b) (E:Tint 3 (b+1) d (child z i) g)
    (J:h≠o) (L:matrix g b o (g (put h x)+r*(o-h))=0):
    Tide.Narrow 3 d r z (put i (put h x)) (Reciprocal.row (b+1) i):=by
  obtain ⟨k,U,V⟩:=Torus.Pencil.Trio.other J
  refine ⟨k-h,sub_ne_zero.mpr V,?_⟩
  rw [Glass.slice_eq H T S I K R P (put_lt h X) E]
  intro y W
  obtain ⟨v,Y,rfl⟩:=mem_image.mp W
  obtain ⟨Z,D⟩:=mem_filter.mp Y
  obtain ⟨a,u,M,rfl⟩:=breakdown (mem_range.mp Z)
  rw [Glass.step_put,put_cast,put_cast]
  rw [put_cast,put_cast] at D
  rcases (show ∀h o k a:F,h≠o → k≠o → k≠h → a=h ∨ a=k ∨ a=o by decide)
    h o k a J U V with rfl|rfl|rfl
  · exact .inl (sub_self _)
  · exact .inr rfl
  have B₁:=sub_eq_iff_eq_add.mp D
  rw [add_comm] at B₁
  exact ((show 0<_ from Wave.present_iff.mp ⟨u,M,B₁⟩).ne' L).elim

theorem mass (H:Feasible 3 (b+2) n z) (T:Tint 3 (b+2) (d+1) z f)
    (S:Solid 3 (b+1) (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (P:3^a<matrix f (b+1) l B) (Q:Tint 3 (b+1) (d+1) (child z i) g)
    (J:h≠o) (L:matrix g b o (U₀+r*(o-h))=0):3^a∣matrix g b h U₀:=by
  have E:0<matrix f (b+1) l B:=lt_trans (by positivity) P
  have Y:(Reciprocal.painted (b+1) l f B).card=matrix f (b+1) l B:=by
    unfold Reciprocal.painted Reciprocal.row
    rw [filter_image,card_image_of_injective _ (put_injective l)]
    rfl
  have X:Reciprocal.Block 3 2 b (put i ∘ put h) z (localz z i h):=
    ((Reciprocal.Block.same 3 b (localz z i h)).prepend
      (Lip.sub H.lip i)).prepend H.lip
  apply Isle.colours H.free (Reciprocal.facing T S I K) R (by rw [Y];exact P) X (by omega)
    (fun x Y=>Reciprocal.row_mem.mpr ⟨put_lt i (put_lt h Y),put_cast _ _⟩)
    (Sheaf.same_row (b+1) i) (Q.down (Lip.sub H.lip i) h) (by omega) U₀
  intro x A₁ C
  apply Isle.narrow H T S I K R E A₁ Q J
  rw [show g (put h x)=U₀ from C,L]
end Torus.Pencil.Arbor.Depth.BranchRay.Isle
