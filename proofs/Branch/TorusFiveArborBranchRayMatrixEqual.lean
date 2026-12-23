import TorusFiveArborBranchRayMatrixDues
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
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

theorem Clan.equal (G:Clan z f A B i l x) (Q:∀h:F,num z i h U₀=6):
    ∃w<3^3,next z i w=U₀ ∧ ∀r:F,r≠0 →
      Flow.toll 3 4 z (put i w) 4 r≤(fan 3 4 r z i w).card:=by
  obtain ⟨w,W,C,P⟩:=G.third_bill Q
  have K:=slack G.node.good.lip G.node.tint (i:=i) W (G.all _ W) 2
  rw [row_sum (i:=i) _ _ _ (by decide:(0:F)≠1)] at K
  have D:=G.budget.three (put_lt i W)
  have L:=G.sibling Q (h:=i+1) (by simp)
  have Y:=G.sibling Q (h:=i-1) (by simp)
  norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at K D
  refine ⟨w,W,C,?_⟩
  intro r R
  rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;> omega

theorem Clan.vanish (G:Clan z f A B i l x) (Q:∀h:F,num z i h U₀=6)
    (W:w<3^3) (C:next z i w=U₀)
    (R:r≠0) (E:Flow.toll 3 4 z (put i w) 4 r≤(fan 3 4 r z i w).card):
    Flow.toll 3 4 z (put i w) 4 r=0:=by
  have M:=agree_digit G.color U₀
  change PartialPrefix 3 3 4 (child z i) (tint 3 4 z ∘ put i) U₀ at M
  have J:=G.volume Q
  change groupSize 3 3 (tint 3 4 z ∘ put i) U₀=18 at J
  have V:=fan_side G.node.shield G.node.good.lip M (d:=4) (by decide) le_rfl (by decide)
    W (G.all _ W) C R
  by_contra! L
  obtain ⟨h,N,y,Y,D⟩:=fan_witness (lt_of_lt_of_le (Nat.pos_of_ne_zero L) E)
  have T:=Halves.mass_cost N.symm Y W C M le_rfl D G.node.good.lip
  have Z:=(G.node.tint.diff (put_lt i W) (put_lt h Y)).mp (match_share G.node.tint W Y D).symm
  have I:=toll_ge (put_lt h Y) Z r
  norm_num only [Nat.reduceAdd,Nat.reducePow] at T V I
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
