import TorusFiveArborBranchRayFerryProhibit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Ferry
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

theorem label_total (f:ℕ→F) (m:ℕ) (U:A≠B) (V:A≠C) (Y:B≠C):
    groupSize 3 m f A+groupSize 3 m f B+groupSize 3 m f C=3^m:=by
  have K:=Peak.three_labels f m A (sub_ne_zero.mpr U.symm)
  rw [add_sub_cancel,(show ∀A B C:F,A≠B→A≠C→B≠C→A-(B-A)=C by decide) A B C U V Y] at K
  exact K

theorem total (f:ℕ→F) (m:ℕ) (i:F) (U:A≠B) (V:A≠C) (Y:B≠C):
    matrix f m i A+matrix f m i B+matrix f m i C=3^m:=
  label_total (f ∘ put i) m U V Y

theorem sum_total (f:ℕ→F) (m:ℕ) (A:F) (I:i≠l) (J:i≠h) (K:l≠h):
    groupSize 3 (m+1) f A=matrix f m i A+(matrix f m l A+matrix f m h A):=by
  have D:=row_sum (i:=i) m f A (sub_ne_zero.mpr I.symm).symm
  rw [add_sub_cancel,(show ∀a b c:F,a≠b→a≠c→b≠c→a-(b-a)=c by decide) i l h I J K] at D
  exact D

theorem pair_bound (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (I:i≠l) (J:i≠h) (K:l≠h) (U:A≠B) (V:A≠C) (Y:B≠C)
    (E:0<matrix f m i A):matrix f m l B+matrix f m h C≤3^m:=by
  obtain ⟨r,R,D,P⟩:=Lens.different3 i l h A B C I.symm J.symm K U V.symm Y.symm
  have N:=Matrix.rays_bound H T E R
  rw [rays_ext _ I J K,←D,←P,add_sub_cancel,add_sub_cancel] at N
  exact N

theorem sides (M:F→F→ℕ)
    (I:i≠l) (J:i≠h) (K:l≠h) (U:A≠B) (V:A≠C) (Y:B≠C)
    (L:0<M l B+M h C) (P:0<M l C+M h B):busy M i A:=by
  obtain ⟨r,R,D,Q⟩:=Lens.different3 i l h A B C I.symm J.symm K U V.symm Y.symm
  apply Landing.reaches M R
  · rw [rays_ext _ I J K,←D,←Q,add_sub_cancel,add_sub_cancel]
    exact L
  rw [rays_ext _ I J K,
    show A+-r*(l-i)=C by
      rw [neg_mul,←D,←sub_eq_add_neg]
      exact (show ∀a b c:F,a≠b→a≠c→b≠c→a-(b-a)=c by decide) A B C U V Y,
    show A+-r*(h-i)=B by
      rw [neg_mul,←Q,←sub_eq_add_neg]
      exact (show ∀a b c:F,a≠b→a≠c→b≠c→a-(b-a)=c by decide) A C B V U Y.symm]
  exact P

theorem Stage.by_three (G:Stage z f) (i o A:F):
    matrix (f ∘ put i) 2 o A=3*matrix (f ∘ put i) 1 o A:=
  Refract.scale (k:=1) (t:=0) ((G.good.restrict i).restrict o).lip
    ((G.tint.down G.good.lip i).down (G.good.restrict i).lip o) A

theorem Stage.seven (G:Stage z f) (X:6<matrix (f ∘ put i) 2 o A):Spot f i A:=by
  refine ⟨o,Groups.enough ?_⟩
  have Y:=G.by_three i o A
  unfold matrix at *
  norm_num only [Nat.reducePow]
  omega

theorem Stage.charge (G:Stage z f) (W:Orchard.Mixed 3 f)
    (I:i≠l) (J:i≠h) (K:l≠h) (S:Spot f i A) (Q:busy (matrix f 3) i A):
    3*matrix f 3 i A+matrix f 3 l A+matrix f 3 h A≤63:=by
  obtain ⟨o,S⟩:=S
  have P:=G.price Q S (W i A)
  have D:=sum_total f 3 A I J K
  have E:=row_sum (i:=i) 3 f A zero_ne_one
  unfold matrix at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Ferry
