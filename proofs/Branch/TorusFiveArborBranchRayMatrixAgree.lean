import TorusFiveArborBranchRayMatrixFrame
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

theorem Frame.agree (Z:Frame f g A r i B)
    (X:x<9) (C:f x=A):g x=B:=by
  by_contra V
  obtain ⟨N,L,_,Q,T⟩:=Z.joined X C V
  have E:∀j i:F,j≠i → ∃h:F,h≠i ∧ h≠j ∧ i-j=j-h:=by decide
  obtain ⟨h,H,J,P⟩:=E _ _ N
  have K:(setOf f A h).card=(setOf f A i).card:=by
    simp only [size] at Q ⊢
    have D:=Z.max (h+1)
    have D₁:=Z.max (h-1)
    have D₂:=Z.max h
    simp only [size] at D D₁ D₂
    unfold matrix at *
    rw [row_sum (i:=h) 1 f A (by decide:(0:F)≠1)] at Q
    omega
  have R:setOf f A h⊆ray f g A r x:=by
    intro w W
    obtain ⟨Y,D,U⟩:=set_info W
    have U₁:g w=B:=by
      by_contra! L₁
      obtain ⟨_,L₂,_⟩:=Z.joined Y D L₁
      have W₁:w∈ray f g A (-r) x:=by
        refine mem_filter.mpr ⟨mem_range.mpr Y,D,by rw [U];exact J,?_⟩
        linear_combination L₂-L
      rw [←T] at W₁
      exact H (U.symm.trans (set_info W₁).2.2)
    refine mem_filter.mpr ⟨mem_range.mpr Y,D,by rw [U];exact J,?_⟩
    rw [U₁,U];linear_combination -L-r*P
  have :=card_le_card R
  have :=(Z.wall _ X C).1
  omega

theorem Clan.same (G:Clan z f A B i l x) (Y:y<3^2) (C:lowerg z i h y=U₀)
    (W:w<3^2) (P:lowerg z i h w=U₀):
    tint 3 3 (base z i h) w=tint 3 3 (base z i h) y:=by
  let g:=lowerg z i h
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
  have D:0<(setOf g U₀ e).card:=by rw [size];change 0<matrix (lowerg z i h) 1 e U₀;omega
  obtain ⟨u,U⟩:=card_pos.mp D
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  let c:=tint 3 3 (base z i h)
  have Z:Frame g c U₀ r e (c u):=by
    refine ⟨R,?_,?_,fun _ I=>G.rigid F₂ U I,?_⟩
    · rw [size];exact F₁
    · intro j;rw [size,size];exact H j
    intro v V C₁
    have B₁:=G.budget_sign (h:=h) R E V C₁
    rw [M]
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ (ray_load T V C₁ r)) B₁.1,
      le_trans (Nat.mul_le_mul_left _ (ray_load T V C₁ (-r))) (B₁.2 (by omega))⟩
  exact (Z.agree W P).trans (Z.agree Y C).symm
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
