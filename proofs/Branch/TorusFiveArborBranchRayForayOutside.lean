import TorusFiveArborBranchRayForayDiagonal
namespace Torus.Pencil.Arbor.Depth.BranchRay.Foray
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

theorem extent (f:ℕ→F) (m:ℕ) (A:F):groupSize 3 m f A≤3^m:=
  (card_le_card (filter_subset _ _)).trans (card_range _).le

theorem cell_cost (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (R:r≠0)
    (P:0<Matrix.rays (matrix f (a+1)) i A r)
    (E:Tint 3 (a+1) d (child z i) g) (L:0<matrix g a l B):
    Matrix.rays (matrix f (a+1)) i A r≤3*matrix g a l B:=by
  have K:=line_eq H T S R P E l B
  unfold matrix groupSize at L
  obtain ⟨x,X⟩:=card_pos.mp L
  obtain ⟨Y,C⟩:=mem_filter.mp X
  have W:=cross_two E (i:=l) (A:=B) (mem_range.mp Y) C r
  have Z:=put_lt l (mem_range.mp Y)
  have V:=Peak.limit H T R (i:=i) (A:=A) Z (S _ Z)
  rw [load_step (Lip.sub H.lip i),pow_succ'] at V
  unfold Matrix.rays at K
  change matrix g a (l+1) (B+r)+matrix g a (l-1) (B-r)≤_ at W
  omega

theorem cell_bound (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (R:r≠0)
    (E:Tint 3 (a+1) d (child z i) g) (W:¬Solid 3 (a+1) g B) (l:F):
    Matrix.rays (matrix f (a+1)) i A r+3*matrix g a l B≤3^(a+1):=by
  have Y:matrix g a l B≤3^a:=extent _ _ _
  by_cases P:0<Matrix.rays (matrix f (a+1)) i A r
  · have K:Room 3 a d (child z i):=by
      refine ⟨r,R,fun x X=>?_⟩
      have :=Peak.limit H T R (i:=i) (A:=A) X (S _ X)
      rw [pow_succ'] at this
      omega
    have L:¬Solid 3 a (g ∘ put l) B:=fun N=>W
      (Matrix.one_color ((H.raise_height (Nat.le_succ n)).restrict i) E K N)
    unfold Solid at L
    push Not at L
    obtain ⟨x,X,N⟩:=L
    let C:=g (put l x)
    have U:B≠C:=Ne.symm N
    obtain ⟨D,V,J⟩:=Torus.Pencil.Trio.other U
    have M:0<matrix g a l C:=Wave.present_iff.mp ⟨x,X,rfl⟩
    have :=cell_cost H T S R P E M
    have :=total g a l U J.symm V.symm
    rw [pow_succ']
    omega
  rw [pow_succ']
  omega

theorem row_bound (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (R:r≠0)
    (E:Tint 3 (a+1) d (child z i) g) (W:¬Solid 3 (a+1) g B):
    Matrix.rays (matrix f (a+1)) i A r+groupSize 3 (a+1) g B≤3^(a+1):=by
  have :=cell_bound H T S R E W 0
  have :=cell_bound H T S R E W 1
  have :=cell_bound H T S R E W 2
  rw [matrix_sum,sumcol]
  omega

theorem square_bound (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A)
    (E:Tint 3 (a+1) d (child z i) g) (W:¬Solid 3 (a+1) g B)
    (I:i≠l) (J:i≠h) (K:l≠h):
    2*groupSize 3 (a+1) g B≤matrix f (a+1) l A+matrix f (a+1) h A:=by
  have L:=row_bound H T S one_ne_zero E W
  have Y:=row_bound H T S (by decide:(-1:F)≠0) E W
  rw [Matrix.rays] at L
  rw [Matrix.rays,←sub_eq_add_neg,sub_neg_eq_add] at Y
  have X:=Peak.three_labels (f ∘ put (i+1)) (a+1) A one_ne_zero
  have Z:=Peak.three_labels (f ∘ put (i-1)) (a+1) A one_ne_zero
  have D:=sum_total f (a+1) A I J K
  have V:=row_sum (i:=i) (a+1) f A zero_ne_one
  unfold matrix at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Foray
