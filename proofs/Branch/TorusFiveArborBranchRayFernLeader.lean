import TorusFiveArborBranchRayFernExterior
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


theorem OpenTips.opposite (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 d z f)
    (V:Binary 3 f A B) (O:A≠B) (J:4≤matrix f 2 i B)
    (R:r≠0) (X:x<3^2) (C:f (put i x)=B):load 2 d r (child z i) x<2:=by
  let l:=i+(A-B)/r
  have I:i≠l:=Ne.symm (by simp [l,div_ne_zero (sub_ne_zero.mpr O) R])
  have E:A-B=r*(l-i):=by
    rw [show l-i=(A-B)/r from add_sub_cancel_left _ _,mul_div_cancel₀ _ R]
  obtain ⟨h,K,L⟩:=Torus.Pencil.Trio.other I
  have D:matrix f 2 l A+matrix f 2 l B=9:=(V.down l).total O
  have P:matrix f 2 l B≤6:=(Q.down l).bound _
  by_cases Z:4≤matrix f 2 l A
  · have U:=Peak.limit H T (i:=i) R X C
    rw [rays_ext _ I L.symm K.symm,←E,add_sub_cancel] at U
    norm_num only [Nat.reducePow] at U
    omega
  have W:matrix f 2 l B=6:=by omega
  apply Nat.lt_of_le_of_lt (Zebra.enough H T X C I R E _ _ (by omega)) (by decide)
  · intro j
    have X₁:matrix (f ∘ put l) 1 j B=2:=(Q.down l).level W j
    have X₂:matrix (f ∘ put l) 1 j A+matrix (f ∘ put l) 1 j B=3:=
      ((V.down l).down j).total O
    omega
  rw [rays_ext _ I.symm K.symm L.symm,show A+r*(i-l)=B by linear_combination E]
  omega

theorem OpenTips.leader (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 (d+2) z f)
    (V:Binary 3 f A B) (O:A≠B) (J:4≤matrix f 2 i B):
    PartialPrefix 3 2 (d+3) (child z i) (f ∘ put i) B:=by
  have K:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  apply (Q.down i).nine (H.restrict i) (T.down H.lip i) J
  exact fun _ R _ X C=>Q.opposite H T V O J R X C

theorem OpenTips.across (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 (d+2) z f)
    (V:Binary 3 f A B) (O:A≠B) (J:9<groupSize 3 3 f B)
    (D:∀r:F,r≠0 → ∀x<3^3,f x=B → 3*load 3 (d+3) r z x<groupSize 3 3 f B):
    PartialPrefix 3 3 (d+4) z f B:=by
  obtain ⟨i,P⟩:∃i:F,groupSize 3 3 f B≤3*matrix f 2 i B:=by
    rw [matrix_sum f 2,sumcol]
    by_contra! R
    have :=R 0;have :=R 1;have :=R 2
    omega
  have W:=Q.leader H T V O (by omega:4≤matrix f 2 i B)
  unfold matrix at P
  apply Peak.gather H.lip (agree_digit T B) W (by omega)
  intro r R x X C
  have :=D r R x X C
  change load 3 (d+3) r z x<groupSize 3 2 (f ∘ put i) B
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
