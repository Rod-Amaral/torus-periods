import TorusFiveArborBranchRayMomentConnect
namespace Torus.Pencil.Arbor.Depth.BranchRay.Glass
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

theorem slice_eq (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (I:i≠l) (K:B-A=r*(l-i)) (R:r≠0)
    (P:0<matrix f (a+1) l B) (X:x<3^(a+1)) (E:Tint 3 (a+1) d (child z i) g):
    Moment.slice r d (put i x) z (Reciprocal.row (a+1) i)=
      ((range (3^(a+1))).filter fun y:ℕ=>g y-g x=r*((y:F)-x)).image (put i):=by
  obtain ⟨y,Y,D⟩:=Wave.present_iff.mpr P
  let V:=Reciprocal.row (a+1) i
  let U:=Reciprocal.painted (a+1) l f B
  have P₁:=Reciprocal.facing T S I K
  have X₀:put i x∈V:=Reciprocal.row_mem.mpr ⟨put_lt i X,put_cast _ _⟩
  have Y₀:put l y∈U:=mem_filter.mpr ⟨Reciprocal.row_mem.mpr ⟨put_lt l Y,put_cast _ _⟩,D⟩
  have J:0<Matrix.rays (matrix f (a+1)) i A r:=by
    obtain ⟨h,J,L⟩:=Torus.Pencil.Trio.other I
    rw [rays_ext _ I L.symm J.symm,show A+r*(l-i)=B by rw [←K];ring]
    exact Nat.add_pos_left P _
  have Z:Reciprocal.coverage 3 1 U≥3^(1-1):=by
    exact card_pos.mpr ⟨_,mem_image_of_mem _ Y₀⟩
  have B₁:=Sheaf.uniform H.free P₁ R (by decide:0<1) (by omega) Z (ZMod.natCast_zmod_val r)
    X₀ (Sheaf.same_row (a+1) i _ X₀) (by decide:1≤2) (by decide)
  rw [show a+1+1-2=a by omega] at B₁
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro y Y
    obtain ⟨v,V,rfl⟩:=mem_image.mp Y
    obtain ⟨V,N⟩:=mem_filter.mp V
    have D:=mem_range.mp V
    exact mem_filter.mpr ⟨Reciprocal.row_mem.mpr ⟨put_lt i D,put_cast _ _⟩,
      (Sector.transfer H.lip i ⟨by simp,line_match E X D N⟩).2⟩
  rw [card_image_of_injective _ (put_injective i),Moment.slice,B₁]
  let w:=fun y:ℕ=>g y-r*y
  let t:=g x-r*x
  have B₂:=Foray.line_le H T S R J E (t+1)
  have B₃:=Foray.line_le H T S R J E (t-1)
  have B₄:=Peak.three_labels w (a+1) t one_ne_zero
  have D₁:((range (3^(a+1))).filter fun y:ℕ=>g y-g x=r*((y:F)-x)).card=
      groupSize 3 (a+1) w t:=by
    apply congrArg Finset.card
    apply filter_congr
    intro y _
    unfold w t
    constructor <;>intro V<;>linear_combination V
  rw [D₁]
  rw [pow_succ'] at B₄
  unfold w at *
  omega

theorem step_put (i:F) (x y:ℕ):Moment.step 3 (put i x) (put i y)=(y:F)-x:=by
  rw [Moment.step,Tree.dx,Int.mul_ediv_cancel_left _ (by decide:(↑(3:ℕ):ℤ)≠0)]
  simp

end Torus.Pencil.Arbor.Depth.BranchRay.Glass
