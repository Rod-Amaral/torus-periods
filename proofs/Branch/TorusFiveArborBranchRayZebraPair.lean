import TorusFiveArborBranchRayRouteConclusion
import TorusFiveArborReciprocalReverse
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay.Route


theorem rev_wt (a d:ℕ) (r:F) (X Y:ℤ):wt a d r (-X) (-Y)=wt a d r X Y:=by
  unfold wt
  apply sum_congr rfl
  intro j _
  simp [Exact,matchAt]

theorem two_slots (H:Feasible 3 3 n z) (T:Tint 3 3 d z g)
    (X:x<3^2) (C:g (put i x)=A) (I:i≠l) (R:r≠0) (E:B-A=r*(l-i))
    (Y:y<3^2) (W:w<3^2) (U:g (put l y)=B) (V:g (put l w)=B)
    (N:(y:F)≠w) (Z:wt 2 d r ((w:ℤ)-y) (child z l w-child z l y)=0):
    load 2 d r (child z i) x≤1:=by
  have B₁:Reciprocal.Block 3 1 2 (put i) z (child z i):=
    (Reciprocal.Block.same 3 2 (child z i)).prepend H.lip
  let S:Finset ℕ:={put l y,put l w}
  have K:∀u∈S,u<3^(1+(1+1)):=by
    intro u P
    simp only [S,mem_insert,mem_singleton] at P
    rcases P with rfl|rfl
    · exact put_lt _ Y
    exact put_lt _ W
  have D:∀u∈S,Exact 3 0 ((u:ℤ)-put i x) ∧ matchAt 3 d 0 r ((u:ℤ)-put i x) (z u-z (put i x)):=by
    intro u P
    simp only [S,mem_insert,mem_singleton] at P
    rcases P with rfl|rfl
    · exact Sector.aim T Y X U C E I
    exact Sector.aim T W X V C E I
  have Z₁:wt 3 d r ((put l w:ℤ)-put l y) (z (put l w)-z (put l y))=0:=by
    rw [dx,dy H.lip,wt_step,Z,mul_zero]
  have Z₂:wt 3 d r ((put l y:ℤ)-put l w) (z (put l y)-z (put l w))=0:=by
    rw [←neg_sub (put l w:ℤ),←neg_sub (z (put l w)),rev_wt,Z₁]
  have P:=Reciprocal.trade (a:=1) H.free B₁ (by decide) R X K D (by
    intro u U v V N
    simp only [S,mem_insert,mem_singleton] at U V
    rcases U with rfl|rfl <;>rcases V with rfl|rfl <;>first | exact Z₁ | exact Z₂ | simp at N)
  have L:put l y%3^2≠put l w%3^2:=by
    intro L
    have Q:(↑(3:ℕ):ℤ)^2∣(put l w:ℤ)-put l y:=by
      rw [←Int.modEq_iff_dvd,←Nat.cast_pow,Int.natCast_modEq_iff]
      exact L
    rw [dx,pow_succ',mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0),pow_one,
      ←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast] at Q
    exact N Q
  have C₁:Reciprocal.coverage 3 2 S=2:=by
    norm_num at L
    simp [Reciprocal.coverage,S,L]
  norm_num only [Nat.reduceAdd,Nat.reducePow] at P
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
