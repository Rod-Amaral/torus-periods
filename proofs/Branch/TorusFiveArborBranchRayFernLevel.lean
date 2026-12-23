import TorusFiveArborBranchRayFernBinary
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


def OpenTips (a:ℕ) (f:ℕ→F):Prop:=¬ConstantClass (a+1) a f

theorem OpenTips.down (Q:OpenTips (a+1) f) (i:F):OpenTips a (f ∘ put i):=
  fun V=>Q V.up

theorem OpenTips.bound (Q:OpenTips a f) (A:F):groupSize 3 (a+1) f A≤2*3^a:=by
  induction a generalizing f with
  | zero=>
    by_contra! L
    have V:Solid 3 1 f A:=Groups.enough (by norm_num at L ⊢;omega)
    exact Q ⟨0,by decide,fun _ Y _=>(V _ Y).trans (V _ (by decide:0<3^1)).symm⟩
  | succ a ih=>
    rw [row_sum (i:=0) _ _ _ zero_ne_one,pow_succ']
    have :=ih (Q.down 0)
    have :=ih (Q.down (0+1))
    have :=ih (Q.down (0-1))
    omega

theorem OpenTips.level (Q:OpenTips (a+1) f)
    (P:groupSize 3 (a+2) f A=2*3^(a+1)) (i:F):matrix f (a+1) i A=2*3^a:=by
  rw [row_sum (i:=i) _ _ _ zero_ne_one,pow_succ'] at P
  have :=(Q.down i).bound A
  have :=(Q.down (i+1)).bound A
  have :=(Q.down (i-1)).bound A
  unfold matrix
  omega

theorem OpenTips.pair (Q:OpenTips 1 f) (H:Feasible 3 2 n z) (T:Tint 3 2 (d+1) z f)
    (V:4≤groupSize 3 2 f A):
    ∃i:F,matrix f 1 i A=2 ∧ PartialPrefix 3 1 (d+2) (child z i) (f ∘ put i) A:=by
  have h₁:=H.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain ⟨i,X,R⟩:=(Peak.table H T (by
    intro j u F₁
    have P:matrix f 1 j u≤2:=(Q.down j).bound u
    omega)).2.2 A V
  exact ⟨i,X,Peak.pair_rise H T R⟩

theorem OpenTips.nine (Q:OpenTips 1 f) (H:Feasible 3 2 n z) (T:Tint 3 2 (d+1) z f)
    (V:4≤groupSize 3 2 f A)
    (D:∀r:F,r≠0 → ∀x<3^2,f x=A → load 2 (d+2) r z x<2):
    PartialPrefix 3 2 (d+3) z f A:=by
  obtain ⟨i,X,P⟩:=Q.pair H T V
  unfold matrix at X
  apply Peak.gather H.lip (agree_digit T A) P (by omega)
  rw [X];exact D

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
