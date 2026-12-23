import TorusFiveArborBranchRayFernHighest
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


theorem OpenTips.resound (Q:OpenTips 3 f) (H:Feasible 3 4 n z) (T:Tint 3 4 (d+3) z f)
    (V:Binary 4 f A B) (O:A≠B) (J:27<groupSize 3 4 f B)
    (D:∀r:F,r≠0 → ∀x<3^4,f x=B → 3*load 4 (d+4) r z x<groupSize 3 4 f B):
    Echo 3 (d+4) z f B:=by
  obtain ⟨i,F₁,U⟩:=highest f B 3
  norm_num at U
  have K:9<matrix f 3 i B:=by omega
  by_cases P:∃l:F,matrix f 3 l B<matrix f 3 i B
  · obtain ⟨l,P⟩:=P
    have W:=Q.high H T V O K P F₁
    apply (Q.covers V).echo
    unfold matrix at K U
    apply Peak.gather H.lip (agree_digit T B) W (by omega)
    intro r R x X C
    have :=D r R x X C
    change load 4 (d+4) r z x<groupSize 3 3 (f ∘ put i) B
    omega
  push Not at P
  apply equal_echo T (by omega:0<matrix f 3 i B) (fun l=>le_antisymm (F₁ l) (P l))
  intro r R x X C
  have :=D r R x X C
  change load 4 (d+4) r z x<matrix f 3 i B
  omega

theorem Apart.null (P:Apart 3 f i A B)
    (H:Feasible 3 5 n z) (T:Tint 3 5 4 z f) (Q:OpenTips 4 f)
    {σ:ℕ→ℕ} {Z:ℕ→ℤ} (L:Reciprocal.Block 3 2 2 σ (child z i) Z)
    (R:r≠0) (X:x<3^2) (C:f (put i (σ x))=A):load 2 4 r Z x=0:=by
  let l:=i+(B-A)/r
  have I:i≠l:=Ne.symm (by simp [l,div_ne_zero (sub_ne_zero.mpr P.diff.symm) R])
  have E:B-A=r*(l-i):=by
    rw [show l-i=(B-A)/r from add_sub_cancel_left _ _,mul_div_cancel₀ _ R]
  have K:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  apply Fern.echo H T I R E _ L X C
  exact (Q.down l).resound (H.restrict l) (T.down H.lip l) (P.off _ I) P.diff (P.broad _ I)
    (fun _ R₀ _ X₁ D=>P.thin H T I R₀ X₁ D)

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
