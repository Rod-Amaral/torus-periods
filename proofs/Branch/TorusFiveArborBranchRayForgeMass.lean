import TorusFiveArborBranchRayForgeScale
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

theorem Cup.major (G:Cup a b d M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a) (S:Solid 3 (a+1) (f ∘ put i) A):
    2*3^(a+1)<groupSize 3 (a+2) f A:=by
  have E:=G.threshold L S one_ne_zero
  have D:=G.threshold L S (by decide:(-1:F)≠0)
  rw [Matrix.rays] at E
  rw [Matrix.rays,←sub_eq_add_neg,sub_neg_eq_add] at D
  have X:=Peak.three_labels (f ∘ put (i+1)) (a+1) A one_ne_zero
  have Y:=Peak.three_labels (f ∘ put (i-1)) (a+1) A one_ne_zero
  rw [row_sum (i:=i) (a+1) f A zero_ne_one,full_size S]
  have O:Odd (3^(a+1)):=Odd.pow (by decide:Odd 3)
  obtain ⟨k,K⟩:=O
  unfold matrix at *
  omega

theorem Cup.opp (G:Cup a b d M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a) (S:Solid 3 (a+1) (f ∘ put i) A)
    (I:i≠l) (U:A≠B):2*matrix f (a+1) l B≤3^(a+1):=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  have Q:=G.threshold L S R
  rw [rays_ext _ I J.symm K.symm,
    show A+r*(l-i)=B by rw [show r*(l-i)=B-A from div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm),
      add_sub_cancel]] at Q
  omega

theorem Cup.single (G:Cup a b d M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a) (S:Solid 3 (a+1) (f ∘ put i) A)
    (I:i≠l) (U:A≠B) (V:A≠C) (Y:B≠C)
    (P:0<matrix f (a+1) l B)
    (J:i≠h) (K:l≠h):matrix f (a+1) h C=0 ∧ 3^(a+1)<2*matrix f (a+1) h A:=by
  have Z:=pair_bound G.good G.tint I.symm K J U.symm Y V P
  have F₁:matrix f (a+1) i A=3^(a+1):=full_size S
  have M₁:=G.opp L S J U
  have W:=total f (a+1) h U V Y
  obtain ⟨k,H⟩:Odd (3^(a+1)):=Odd.pow (by decide:Odd 3)
  omega

theorem top (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f):Cup 4 2 4 7 z f:=
  ⟨H,T,Flow.root_budget H rfl⟩

theorem in81 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A):
    54<groupSize 3 4 ((f ∘ put i) ∘ put l) A:=
  (((top H T).down i).down l).major (by decide) S

theorem in243 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 4 ((f ∘ put i) ∘ put l) A):
    162<groupSize 3 5 (f ∘ put i) A:=
  ((top H T).down i).major (by decide) S

theorem in729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 5 (f ∘ put i) A):486<groupSize 3 6 f A:=
  (top H T).major (by decide) S

end Torus.Pencil.Arbor.Depth.BranchRay.Forge
