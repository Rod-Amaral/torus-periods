import TorusFiveArborBranchRayPeakBasin
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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

theorem raise (P:PartialPrefix 3 1 d z f A)
    (Q:∀r:F,r≠0 → ∀x<3^1,f x=A → load 1 d r z x<1):
    PartialPrefix 3 1 (d+1) z f A:=by
  intro u U C v V E
  by_cases K:v=u
  · rw [K,sub_self];exact dvd_zero _
  have J:Exact 3 0 ((v:ℤ)-u):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
    intro Z
    have :=congrArg ZMod.val Z
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using U:u<3),
      Nat.mod_eq_of_lt (by simpa using V:v<3)] at this
    exact K this.symm
  have L:=P _ U C _ V E
  by_contra N
  rw [show d+1=0+1+d by omega] at N
  rw [←zero_add d] at L
  obtain ⟨r,R,W⟩:=Pure.sign J L N
  have K₁:=point_cost (by decide:0<1) V J W
  exact (Q r R _ U C).not_ge K₁

def Both (M:F→F→ℕ) (i A:F):Prop:=0<Matrix.rays M i A 1 ∧ 0<Matrix.rays M i A 2

theorem positive (L:Both M i A) (R:r≠0):0<Matrix.rays M i A r:=by
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl
  · exact L.1
  exact L.2

theorem blocked (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (P:Both (matrix f m) i A) (R:r≠0) (X:x<3^m) (C:f (put i x)=A):
    3*load m d r (child z i) x<3^m:=by
  have K:=load_any (d:=d) H.free (put_lt i X) R
  rw [load_step H.lip] at K
  have N:0<cross m d r z i x:=lt_of_lt_of_le (positive P R) (cross_two T X C r)
  omega

theorem pair_rise (H:Feasible 3 2 n z) (T:Tint 3 2 (d+1) z f)
    (P:Both (matrix f 1) i A):PartialPrefix 3 1 (d+2) (child z i) (f ∘ put i) A:=by
  apply raise (agree_digit (T.down H.lip i) A)
  intro r R y Y C
  have K:=blocked H T P R Y C;norm_num at K;omega

theorem pay_two (H:Lip 3 z) (P:PartialPrefix 3 1 4 z f A) (Q:groupSize 3 1 f A=2):
    ∃w<3^1,f w=A ∧ 1≤need 1 3 4 z w:=by
  have K₀:0<groupSize 3 1 f A:=by omega
  obtain ⟨w,W⟩:=card_pos.mp K₀
  obtain ⟨Y,C⟩:=mem_filter.mp W
  obtain ⟨o,u,U,rfl⟩:=breakdown (mem_range.mp Y)
  have E:=price_step H P (i:=o) U C 3
  have K:groupSize 3 0 (f ∘ put o) A≤1:=
    le_trans (card_filter_le _ _) (card_range _).le
  norm_num only [Nat.reduceAdd] at E
  exact ⟨_,mem_range.mp Y,C,by omega⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Peak
