import TorusFiveArborBranchRayPeakMissing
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


theorem deposit (H:Lip 3 z) (X:x<3^m) (i:F) (D b:ℕ):
    3*need m b D (child z i) x≤need (m+1) b D z (put i x):=by
  let c:ℕ→F:=fun y=>if (3:ℤ)^D∣z y-z (put i x) then 1 else 0
  have K (u:ℕ):c u=1 ↔ (3:ℤ)^D∣z u-z (put i x):=by simp [c]
  have C:PartialPrefix 3 (m+1) D z c 1:=by
    intro u _ U v _ V
    have :=dvd_sub ((K v).mp V) ((K u).mp U)
    rwa [sub_sub_sub_cancel_right] at this
  have T:=price_step H C (i:=i) X ((K _).mpr (by simp)) b
  rw [row_sum (i:=i) m c 1 zero_ne_one] at T
  omega

theorem Basin.gate (G:Basin z g) (E:groupSize 3 3 g A ≤ groupSize 3 2 (g ∘ put i) A)
    (X:x<3^2) (C:g (put i x)=A) (R:r≠0):load 2 3 r (child z i) x=0:=by
  rw [row_sum (i:=i) 2 g A zero_ne_one] at E
  have P (u:F) (U:u≠0):groupSize 3 2 (g ∘ put (i+1)) (A+u)+
      groupSize 3 2 (g ∘ put (i-1)) (A-u)+3*load 2 3 u (child z i) x≤9:=by
    have T:=cross_two G.color (i:=i) X C u
    have V:=load_any (d:=3) G.good.free (put_lt i X) U
    rw [load_step G.good.lip] at V
    exact (Nat.add_le_add_right T _).trans V
  have P₁:=P r R;have P₂:=P (-r) (neg_ne_zero.mpr R)
  rw [←sub_eq_add_neg,sub_neg_eq_add] at P₂
  have T₁:=three_labels (g ∘ put (i+1)) 2 A R
  have T₂:=three_labels (g ∘ put (i-1)) 2 A R
  norm_num only [Nat.reducePow] at T₁ T₂
  omega

theorem Basin.pass (G:Basin z g) (E:groupSize 3 3 g A ≤ groupSize 3 2 (g ∘ put i) A)
    (S:Solid 3 1 ((g ∘ put i) ∘ put h) A) (M:Mixed g):
    PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  have P (x:ℕ) (X:x<3^2) (C:g (put i x)=A):
      (3:ℤ)^4∣child z i x-child z i (put h 0):=by
    obtain ⟨o,v,V,rfl⟩:=breakdown X
    by_cases J:o=h
    · subst o
      rw [dy H.lip]
      exact dvd_mul_of_dvd_right (G.solid M S _ (by decide) _ V) _
    by_contra Z
    obtain ⟨r,R,D⟩:=Halves.slope (agree_digit T A) J (by decide:0<3^1) V (S _ (by decide)) C Z
    have I:Exact 3 0 ((put o v:ℤ)-put h 0):=by
      refine ⟨by simp,?_⟩
      rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      simpa only [Int.cast_natCast,put_cast] using Ne.symm J
    have L:=point_cost (by decide:0<2) (put_lt o V) I D
    have K:=G.gate E (put_lt (a:=1) h (by decide:0<3^1)) (S _ (by decide)) R
    rw [K] at L
    exact (by decide:¬(3:ℕ)^0≤0) L
  intro u U C v V D
  have :=dvd_sub (P v V D) (P u U C)
  rwa [sub_sub_sub_cancel_right] at this

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
