import TorusFiveArborBranchRayForgeLeak
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forge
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

theorem cover (P:∀h:F,0<matrix (f ∘ put l) m h B):
    3≤Reciprocal.coverage 3 2 (Reciprocal.painted (m+1) l f B):=by
  have K:=Reciprocal.counts (m+1) 1 l f B
  have X:Reciprocal.emptyClasses (m+1) 1 l f B=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro w W
    obtain ⟨U,N⟩:=mem_filter.mp W
    have T:=P (w:F)
    unfold matrix groupSize at T
    obtain ⟨x,Y⟩:=card_pos.mp T
    obtain ⟨V,Z⟩:=mem_filter.mp Y
    apply N _ (put_lt (w:F) (mem_range.mp V)) _ Z
    rw [←Int.natCast_modEq_iff,Nat.cast_pow,pow_one,←ZMod.intCast_eq_intCast_iff,
      Int.cast_natCast,Int.cast_natCast,put_cast]
  rw [X,card_empty,zero_add,pow_one] at K
  exact K

theorem by_three (G:Cup 2 4 2 7 z f)
    (S:Solid 3 3 (f ∘ put i) A) (I:i≠l) (U:A≠B)
    (P:∀h:F,0<matrix (f ∘ put l) 2 h B)
    (T:Tint 3 3 2 (child z i) g) (h u:F):
    3∣matrix g 2 h u:=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have X:Reciprocal.Block 3 2 2 (put i ∘ put h) z (localz z i h):=
    ((Reciprocal.Block.same 3 2 (localz z i h)).prepend
      (G.good.restrict i).lip).prepend G.good.lip
  exact Sheaf.colours G.good.free (Reciprocal.facing G.tint S I K) R (k:=2)
    (by decide) (by decide) (cover P) X rfl
    (fun x Y=>Reciprocal.row_mem.mpr ⟨put_lt i (put_lt h Y),put_cast _ _⟩)
    (Sheaf.same_row 3 i) (by decide) (by decide)
    (T.down (G.good.restrict i).lip h) (by decide) u

theorem diagonal (H:Feasible 3 3 n z) (T:Tint 3 3 2 z g)
    (D:∀h u:F,3∣matrix g 2 h u)
    (U:∀x<3^3,load 3 2 r z x≤5) (I:i≠l) (J:i≠h) (K:l≠h)
    (Y:∀h u:F,matrix g 2 h u≤6) (A:F):
    matrix g 2 i A+matrix g 2 l (A+r*(l-i))+matrix g 2 h (A+r*(h-i))≤6:=by
  let B:=A+r*(l-i)
  let C:=A+r*(h-i)
  have V (t u:F) (Z:0<matrix g 2 t u):Matrix.rays (matrix g 2) t u r≤5:=by
    unfold matrix groupSize at Z
    obtain ⟨x,X⟩:=card_pos.mp Z
    obtain ⟨P,Q⟩:=mem_filter.mp X
    have W:=cross_two T (i:=t) (A:=u) (mem_range.mp P) Q r
    have L:=U _ (put_lt t (mem_range.mp P))
    rw [load_step H.lip] at L
    exact W.trans ((Nat.le_add_right _ _).trans L)
  have X:=V i A
  have M:=V l B
  have N:=V h C
  rw [rays_ext _ I J K] at X
  rw [rays_ext _ I.symm K J,show B+r*(i-l)=A by unfold B;ring,
    show B+r*(h-l)=C by unfold B C;ring] at M
  rw [rays_ext _ J.symm K.symm I,show C+r*(i-h)=A by unfold C;ring,
    show C+r*(l-h)=B by unfold B C;ring] at N
  have :=D i A
  have :=D l B
  have :=D h C
  have :=Y i A
  have :=Y l B
  have :=Y h C
  unfold B C at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Forge
