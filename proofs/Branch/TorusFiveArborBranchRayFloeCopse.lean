import TorusFiveArborBranchRayFloeTempest
namespace Torus.Pencil.Arbor.Depth.BranchRay.Floe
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



def Smaller : ℕ→(ℕ→F)→Prop
  | 0,f=>∀A:F,groupSize 3 3 f A≤17
  | m+1,f=>∀i:F,Smaller m (f ∘ put i)

structure Copse (m:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B C:F):Prop where
  good:Feasible 3 (m+3) (m+11) z
  color:Tint 3 (m+3) (m+2) z f
  openTips:OpenTips (m+2) f
  cap:Smaller m f
  small:m≤3
  ne:A≠B
  left:A≠C
  right:B≠C
  ledger:∃D:Quorum.Poll,Quorum.Model (m+2) f D ∧ D.win C=0

theorem Copse.swap (G:Copse m z f A B C):Copse m z f B A C:=
  ⟨G.good,G.color,G.openTips,G.cap,G.small,G.ne.symm,G.right,G.left,G.ledger⟩

theorem Copse.down (G:Copse (m+1) z f A B C) (i:F):
    Copse m (child z i) (f ∘ put i) A B C:=by
  obtain ⟨D,M,U⟩:=G.ledger
  obtain ⟨L,V⟩:=Ready.rows (a:=m+2) (readiness (by have :=G.small;omega:m+2≤4)) G.good G.color G.openTips
  rw [win_model V G.good G.color M] at U
  exact ⟨G.good.restrict i,G.color.down G.good.lip i,G.openTips.down i,G.cap i,
    by have :=G.small;omega,G.ne,G.left,G.right,_,(V i).model,absent_row U i⟩

theorem Copse.range (G:Copse m z f A B C):
    10*3^m≤groupSize 3 (m+3) f A ∧ groupSize 3 (m+3) f A≤17*3^m:=by
  induction m generalizing z f with
  | zero=>
    obtain ⟨D,M,U⟩:=G.ledger
    obtain ⟨L,R⟩:=Fern.board G.good G.color G.openTips
    rw [win_unique M R.model] at U
    have V:=R.model.scale.mass
    rw [Braid.row _ G.ne G.left G.right,U,add_zero] at V
    have X:0<L.win A:=by
      by_contra! X
      have E:L.win B=3^2:=by omega
      have Y:=R.model.scale.one E
      have W:=G.cap B
      rw [R.model.count,E,Y] at W
      norm_num at W
    have J:=R.above A X
    refine ⟨?_,G.cap A⟩
    rw [R.model.count]
    norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at J ⊢
    omega
  | succ m ih=>
    rw [sizes,sum3,pow_succ']
    have :=ih (G.down 0)
    have :=ih (G.down 1)
    have :=ih (G.down 2)
    omega

theorem Copse.root (G:Copse 3 z f A B C):Tempest 5 6 z f A:=by
  have H:=G.good
  have T:=G.color
  obtain ⟨L,V⟩:=ready243.rows H T G.openTips
  apply Tempest.root
  apply Fit.join H.lip
  intro i
  have J:(L i).win A<3^4:=by
    rcases lt_or_eq_of_le ((V i).most A) with K|K
    · exact K
    have :=V.uniform K
    have :=(G.down i).range
    norm_num at this ⊢
    norm_num at *
    omega
  apply ((V i).fit A J).raise
  intro r R x X C₀
  let l:=i-(A-B)/r
  have I:l≠i:=by simp [l,div_ne_zero (sub_ne_zero.mpr G.ne) R]
  have E:A-B=r*(i-l):=by
    rw [show i-l=(A-B)/r from sub_sub_cancel _ _,mul_div_cancel₀ _ R]
  have K:=anchor_count T (i:=i) X C₀ I (r:=r) (A:=A) (U₀:=B) (by linear_combination -E)
  have L₁:=load_any (d:=5) H.free (put_lt i X) R
  rw [load_step H.lip] at L₁
  have :=(G.down l).swap.range
  norm_num at this K L₁ ⊢
  omega


end Torus.Pencil.Arbor.Depth.BranchRay.Floe
