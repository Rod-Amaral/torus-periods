import TorusFiveArborAtriumHeavy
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

-- Adapted from TorusFiveArborBranchRayMatrixAgree for a row with two exterior colors.
theorem Pane.same (G:Pane z f A B i l x) (Y:y<3^2) (C:BranchRay.Matrix.lowerg z i h y=U₀)
    (W:w<3^2) (P:BranchRay.Matrix.lowerg z i h w=U₀):
    tint 3 3 (BranchRay.Matrix.base z i h) w=tint 3 3 (BranchRay.Matrix.base z i h) y:=by
  let g:=BranchRay.Matrix.lowerg z i h
  have T:=G.color.down G.good.lip h
  have K:0<groupSize 3 2 g U₀:=card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,C⟩⟩
  have M:groupSize 3 2 g U₀=num z i h U₀:=rfl
  by_cases L:groupSize 3 2 g U₀≤1
  · have E:y=w:=by
      apply card_le_one.mp L
      · exact mem_filter.mpr ⟨mem_range.mpr Y,C⟩
      exact mem_filter.mpr ⟨mem_range.mpr W,P⟩
    rw [E]
  obtain ⟨e,H,F₁,F₂⟩:=G.heavy (h:=h) (U₀:=U₀) K
  have D:0<(BranchRay.Matrix.setOf g U₀ e).card:=by rw [size];change 0<matrix (BranchRay.Matrix.lowerg z i h) 1 e U₀;omega
  obtain ⟨u,U⟩:=card_pos.mp D
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  let c:=tint 3 3 (BranchRay.Matrix.base z i h)
  have Z:BranchRay.Matrix.Frame g c U₀ r e (c u):=by
    refine ⟨R,?_,?_,fun _ I=>G.rigid F₂ U I,?_⟩
    · rw [size];exact F₁
    · intro j;rw [size,size];exact H j
    intro v V C₁
    have B₁:=G.budget_sign (h:=h) R E V C₁
    rw [M]
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (ray_load T V C₁ r)) B₁.1,
      le_trans (Nat.mul_le_mul_left _ (ray_load T V C₁ (-r))) (B₁.2 (by omega))⟩
  exact (Z.agree W P).trans (Z.agree Y C).symm


-- Adapted from TorusFiveArborBranchRayMatrixJoin for a row with two exterior colors.
theorem Pane.shield (G:Pane z f A B i l x) (t:F):
    Sector.Shield 3 3 3 6 (child z i) (BranchRay.Matrix.next z i) t:=by
  intro d K W r R y Y _
  exact BranchRay.Matrix.focus G.node.shield G.node.good.lip i d K W r R _ Y (G.all _ Y)

theorem Pane.agreed (G:Pane z f A B i l x) (h t:F):
    PartialPrefix 3 2 4 (BranchRay.Matrix.base z i h) (BranchRay.Matrix.lowerg z i h) t:=by
  intro y Y C w W E
  exact equal_tint (((G.color.down G.good.lip h).diff Y W).mp (C.trans E.symm))
    (G.same Y C W E)

theorem Pane.whole (G:Pane z f A B i l x) (K:∀h:F,5≤num z i h U₀):
    PartialPrefix 3 3 5 (child z i) (BranchRay.Matrix.next z i) U₀:=by
  apply BranchRay.Matrix.cohere (G.shield U₀) G.good.lip (fun h=>G.agreed h U₀) (agree_digit G.color U₀) _
    (by decide) (by decide)
  intro j k
  have E:5≤groupSize 3 2 (BranchRay.Matrix.next z i ∘ put j) U₀:=K j
  have E₁:5≤groupSize 3 2 (BranchRay.Matrix.next z i ∘ put k) U₀:=K k
  norm_num;omega


-- Adapted from TorusFiveArborBranchRayMatrixDeep for a row with two exterior colors.
theorem Pane.third (G:Pane z f A B i l x) (Q:num z i h U₀=6) (o:F):
    PartialPrefix 3 1 4 (child (BranchRay.Matrix.base z i h) o) (BranchRay.Matrix.lowerg z i h ∘ put o) U₀:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  apply trio_push (G.good.restrict h).lip (G.agreed h U₀) _ o
  intro ρ V u U C
  have I:=G.budget_sign R E U C
  have F₁:=I.2 (by omega)
  unfold BranchRay.Matrix.base at I F₁
  rcases (show ∀r ρ:F,r≠0 → ρ≠0 → ρ=r ∨ ρ= -r by decide) r ρ R V with rfl|rfl <;> omega

theorem Pane.two (G:Pane z f A B i l x) (Q:num z i h U₀=6) (o:F):
    groupSize 3 1 (BranchRay.Matrix.lowerg z i h ∘ put o) U₀=2:=by
  have K (s:F):groupSize 3 1 (BranchRay.Matrix.lowerg z i h ∘ put s) U₀≤2:=(G.rows h).2.1 s U₀
  change groupSize 3 2 (BranchRay.Matrix.lowerg z i h) U₀=6 at Q
  rw [row_sum (i:=o) 1 _ _ (by decide:(0:F)≠1)] at Q
  have :=K o;have :=K (o+1);have :=K (o-1);omega

theorem Pane.six (G:Pane z f A B i l x) (Q:num z i h U₀=6):
    PartialPrefix 3 2 5 (BranchRay.Matrix.base z i h) (BranchRay.Matrix.lowerg z i h) U₀:=by
  apply BranchRay.Matrix.cohere (BranchRay.Matrix.focus (G.shield U₀) G.good.lip h) (G.good.restrict h).lip
    (G.third Q) (G.agreed h U₀) _ (by decide) (by decide)
  intro j k
  change 3^1<groupSize 3 1 (BranchRay.Matrix.lowerg z i h ∘ put j) U₀+groupSize 3 1 (BranchRay.Matrix.lowerg z i h ∘ put k) U₀
  rw [G.two Q,G.two Q]
  decide

theorem Pane.fourth (G:Pane z f A B i l x) (Q:num z i h U₀=6) (o:F):
    PartialPrefix 3 1 5 (child (BranchRay.Matrix.base z i h) o) (BranchRay.Matrix.lowerg z i h ∘ put o) U₀:=by
  apply trio_push (G.good.restrict h).lip (G.six Q) _ o
  intro r R u U _
  have Y:=put_lt h U
  have V:=G.node.margin 4 (by decide) (by decide) r R _ (put_lt i Y) (G.all _ Y)
  rw [load_step G.node.good.lip,load_step G.good.lip] at V
  omega

end Torus.Pencil.Arbor.Depth.Atrium
