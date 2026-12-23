import TorusFiveArborBranchRayFernScattered
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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


theorem ready243:Ready 4:=by
  apply island.up
  intro z n f L H T Q G i A B O J W U
  have K:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have P:=G.apart H T O J W U
  have D (r:F) (R:r≠0) (x:ℕ) (X:x<3^4) (C:f (put i x)=A):load 4 4 r (child z i) x<18:=by
    have :=G.exposure H T O J W U R X C
    norm_num at this
    omega
  apply toward H T Q P _ D
  by_contra V
  have E:Scattered (child z i) (f ∘ put i) A:=
    from_row (Q.down i) (H.restrict i) (T.down H.lip i) P.full D V
  obtain ⟨C,Z,Y⟩:=Torus.Pencil.Trio.other O
  have K₁:12≤matrix f 4 i C:=E.mass Y.symm
  apply E.close (H.restrict i) (T.down H.lip i)
  intro r R x X D₁
  have :=G.extra H T J W P Y.symm Z.symm R X D₁
  norm_num at this
  omega

theorem model729 (H:Feasible 3 6 n z) (T:Tint 3 6 5 z f) (Q:OpenTips 5 f):
    ∃D:Quorum.Poll,Quorum.Model 5 f D ∧ Above 243 D:=by
  obtain ⟨L,G⟩:=ready243.rows H T Q
  have K:=G.limits H T
  exact ⟨_,Quorum.Model.join (fun i=>(G i).model) K.rules,K.dense⟩

theorem large729 (H:Feasible 3 6 n z) (T:Tint 3 6 5 z f) (Q:OpenTips 5 f):
    ∃A:F,324≤groupSize 3 6 f A:=by
  obtain ⟨_,G,_⟩:=model729 H T Q
  obtain ⟨A,W⟩:=G.scale.large
  refine ⟨A,?_⟩
  rw [G.count]
  norm_num at W
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
