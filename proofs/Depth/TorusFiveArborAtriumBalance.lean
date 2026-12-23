import TorusFiveArborAtriumBill
namespace Torus.Pencil.Arbor.Depth.Atrium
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
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.BranchRay
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}

-- Adapted from TorusFiveArborBranchRayMatrixToll for a row with two exterior colors.
theorem Pane.competing (G:Pane z f A B i l x) (Q:∀h:F,num z i h U₀=6)
    (N:h≠i) (P:A≠C₀):groupSize 3 3 (f ∘ put h) C₀≤9:=by
  obtain ⟨y,Y,C⟩:=G.another Q
  let r:=(C₀-A)/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr P.symm) (sub_ne_zero.mpr N)
  have E:C₀-A=r*(h-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm
  let o:=(U₀-BranchRay.Matrix.next z i (put (0:F) y))/r
  have O:o≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm C)) R
  have W:U₀-BranchRay.Matrix.next z i (put (0:F) y)=r*(o-0):=by
    rw [sub_zero];exact (mul_div_cancel₀ _ R).symm
  have K:=anchor_count G.color (i:=0) Y rfl O W
  have L:=anchor_count G.node.tint (i:=i) (put_lt 0 Y) (G.all _ (put_lt 0 Y)) N E
  have V:=load_any (d:=3) G.node.good.free (put_lt i (put_lt 0 Y)) R
  rw [load_step G.node.good.lip,load_step G.good.lip] at V
  have F₁:groupSize 3 2 (BranchRay.Matrix.next z i ∘ put o) U₀=6:=Q o
  norm_num at V
  omega

theorem Pane.reserve (G:Pane z f A B i l x) (Q:∀h:F,num z i h U₀=6) (N:h≠i):
    9≤groupSize 3 3 (f ∘ put h) A:=by
  have K:=G.competing Q N (C₀:=A+1) (by simp)
  have L:=G.competing Q N (C₀:=A-1) ((show ∀a:F,a≠a-1 by decide) A)
  have T:=Caravan.shifted (f ∘ put h) 3 A
  norm_num only [Nat.reducePow] at T
  omega


-- Adapted from TorusFiveArborBranchRayMatrixEqual for a row with two exterior colors.
theorem Pane.equal (G:Pane z f A B i l x) (Q:∀h:F,num z i h U₀=6):
    ∃w<3^3,BranchRay.Matrix.next z i w=U₀ ∧ ∀r:F,r≠0 →
      Flow.toll 3 4 z (put i w) 4 r≤(fan 3 4 r z i w).card:=by
  obtain ⟨w,W,C,P⟩:=G.third_bill Q
  have K:=slack G.node.good.lip G.node.tint (i:=i) W (G.all _ W) 2
  rw [row_sum (i:=i) _ _ _ (by decide:(0:F)≠1)] at K
  have D:=G.budget.three (put_lt i W)
  have L:=G.reserve Q (h:=i+1) (by simp)
  have Y:=G.reserve Q (h:=i-1) (by simp)
  obtain ⟨o,O,S⟩:=G.friend
  have F₁:=full_size S
  norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at K D F₁
  refine ⟨w,W,C,?_⟩
  intro r R
  rcases (show ∀i o:F,o≠i → o=i+1 ∨ o=i-1 by decide) i o O with rfl|rfl <;>
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;> omega

end Torus.Pencil.Arbor.Depth.Atrium
