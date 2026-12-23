import TorusFiveArborBranchRayForayCore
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

/-- A solid group excludes a large exterior ray even across two levels. -/
theorem far (G:Cup (a+1) b (d+1) M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a)
    (S:Solid 3 (a+1) ((f ∘ put i) ∘ put o) A) (R:r≠0):
    2*Matrix.rays (matrix f (a+2)) i A r≤3^(a+2):=by
  by_contra! Y
  let q:=(3^(a+1)-1)/2
  have P:=Nat.pow_pos (by decide:0<3) (n:=a+1)
  apply over_half (G.down i) L S R (q:=q) (by unfold q;omega)
  intro x X C
  have T:=Peak.limit G.good G.tint R (i:=i) (A:=A) X C
  change Matrix.rays (matrix f (a+2)) i A r+3*load (a+2) (d+1) r (child z i) x≤3^(a+2) at T
  rw [pow_succ' _ (a+1)] at T Y
  unfold q
  omega

theorem far_opp (G:Cup (a+1) b (d+1) M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a)
    (S:Solid 3 (a+1) ((f ∘ put i) ∘ put o) A)
    (I:i≠l) (U:A≠B):2*matrix f (a+2) l B≤3^(a+2):=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
  have Q:=far G L S R
  rw [rays_ext _ I J.symm K.symm,
    show A+r*(l-i)=B by rw [show r*(l-i)=B-A from div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm),
      add_sub_cancel]] at Q
  omega

theorem far_major (G:Cup (a+1) b (d+1) M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a)
    (S:Solid 3 (a+1) ((f ∘ put i) ∘ put o) A):
    5*3^(a+1)<groupSize 3 (a+3) f A:=by
  obtain ⟨l,h,I,J,K⟩:∃l h:F,i≠l ∧ i≠h ∧ l≠h:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have D:=far G L S one_ne_zero
  have E:=far G L S (by decide:(-1:F)≠0)
  have P:=charges f A (a+2) I J K
  have V:2*3^(a+1)<matrix f (a+2) i A:=(G.down i).major L S
  rw [sum_total _ _ _ I J K]
  rw [pow_succ' _ (a+1)] at D E P
  omega

theorem same (G:Cup (a+1) b (d+1) M z f)
    (L:3*M<6*(a+1)+Reserve.penalty a)
    (S:Solid 3 (a+1) ((f ∘ put i) ∘ put o) A)
    (V:Solid 3 (a+1) ((f ∘ put l) ∘ put h) B):A=B:=by
  by_contra U
  have E:2*3^(a+1)<matrix f (a+2) l B:=(G.down l).major L V
  by_cases I:i=l
  · subst l
    obtain ⟨C,Y,Z⟩:=Torus.Pencil.Trio.other U
    have X:=total f (a+2) i U Z.symm Y.symm
    have D:2*3^(a+1)<matrix f (a+2) i A:=(G.down i).major L S
    rw [pow_succ' _ (a+1)] at X
    omega
  have X:=far_opp G L S I U
  rw [pow_succ' _ (a+1)] at X
  omega

theorem over243 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 3 (((f ∘ put i) ∘ put l) ∘ put h) A):
    135<groupSize 3 5 (f ∘ put i) A:=
  far_major ((Forge.top H T).down i) (by decide) S

theorem over729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 4 ((f ∘ put i) ∘ put l) A):
    405<groupSize 3 6 f A:=
  far_major (Forge.top H T) (by decide) S

end Torus.Pencil.Arbor.Depth.BranchRay.Foray
