import TorusFiveArborBranchRayGateToll
namespace Torus.Pencil.Arbor.Depth.BranchRay.Gate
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

theorem Fork.impossible (G:Fork z f i l h A r):False:=by
  rcases G.tight with E|E
  · obtain ⟨_,_,P⟩:=G.bright E
    exact P.impossible
  obtain ⟨_,_,P⟩:=G.swap.bright E
  exact P.impossible

/-- A solid group of 27 forces a two-thirds bound three levels higher. -/
theorem far729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 3 (((f ∘ put i) ∘ put l) ∘ put o) A)
    (R:r≠0):Matrix.rays (matrix f 5) i A r≤162:=by
  by_contra! L
  obtain ⟨_,_,P⟩:=opening H T S R L
  exact P.impossible

theorem opp729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 3 (((f ∘ put i) ∘ put l) ∘ put o) A)
    (I:i≠h) (U:A≠B):matrix f 5 h B≤162:=by
  let r:=(B-A)/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  obtain ⟨w,K,J⟩:=Torus.Pencil.Trio.other I
  have Q:=far729 H T S R
  rw [rays_ext _ I J.symm K.symm,
    show A+r*(h-i)=B by rw [show r*(h-i)=B-A from div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm),
      add_sub_cancel]] at Q
  omega

theorem mass729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (S:Solid 3 3 (((f ∘ put i) ∘ put l) ∘ put o) A):
    315≤groupSize 3 6 f A:=by
  obtain ⟨h,w,I,J,K⟩:∃h w:F,i≠h ∧ i≠w ∧ h≠w:=
    ⟨i+1,i-1,(show ∀i:F,i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1 by decide) i⟩
  have D:=far729 H T S one_ne_zero
  have E:=far729 H T S (by decide:(-1:F)≠0)
  have P:=charges f A 5 I J K
  have V:153≤matrix f 5 i A:=over153 ((Forge.top H T).down i) S
  rw [sum_total _ _ _ I J K]
  omega

theorem high729 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f):
    ∃A:F,315≤groupSize 3 6 f A:=by
  obtain ⟨i,Q⟩:=slice_down (Forest.solid27 H T)
  obtain ⟨o,Q⟩:=slice_down Q
  obtain ⟨l,x,_,Q⟩:=slice_down Q
  let A:=f (put i (put o (put l x)))
  have S:Solid 3 3 (((f ∘ put i) ∘ put o) ∘ put l) A:=fun y Y=>Q y Y (by simp)
  exact ⟨A,mass729 H T S⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Gate
