import TorusFiveArborSurveyMenu
namespace Torus.Pencil.Arbor.Depth.Survey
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
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal

def sample (a b c:ℕ) (i u:F):ℕ:=
   Zebra.entry (if i=0 then a else if i=1 then b else c) u

set_option synthInstance.maxSize 12000
set_option maxHeartbeats 24000000

theorem finite:∀a∈menu,∀b∈menu,∀c∈menu,
    let M:=sample a b c
    (∀u:F,9∣sumcol M u) → (∀i:F,Fee M i) → False:=by decide +kernel

theorem impossible (G:Firm z g):False:=by
  let M:=matrix g 3
  have E:sample (Zebra.code (M 0)) (Zebra.code (M 1)) (Zebra.code (M 2))=M:=by
    funext i u
    have V (v:F):M v 0+M v 1+M v 2=27:=col_sum _ _
    rcases Torus.Pencil.Trio.cases3 i with rfl|rfl|rfl <;>
      simp [sample,Zebra.code_entry _ (V _),show (2:F)≠0 by decide,show (2:F)≠1 by decide]
  have K:=finite _ (G.code 0) _ (G.code 1) _ (G.code 2)
  change (∀u:F,9∣sumcol (sample (Zebra.code (M 0)) (Zebra.code (M 1)) (Zebra.code (M 2))) u) →
    (∀i:F,Fee (sample (Zebra.code (M 0)) (Zebra.code (M 1)) (Zebra.code (M 2))) i) → False at K
  rw [E] at K
  refine K ?_ G.fee
  intro u
  unfold M
  rw [←matrix_sum]
  exact G.total u

theorem miss27 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 5 (f ∘ put i) A) (I:i≠l) (N:B≠A):
    Reciprocal.coverage 3 3 (painted 5 l f B)<9:=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr N) (sub_ne_zero.mpr I.symm)
  have K:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  obtain ⟨g,Y⟩:=next_tint H T S 0
  by_contra! C
  exact impossible (firm H T S I K R C 0 Y)

end Torus.Pencil.Arbor.Depth.Survey
