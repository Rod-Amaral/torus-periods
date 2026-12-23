import TorusFiveArborAnchorPairAlign
import TorusFiveArborGroupThree
namespace Torus.Pencil.Arbor.Depth.AnchorPair
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t m j q r e : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h ρ σ A B : F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
variable {c s t₀ r₀ e₀ L R C D G V W X Y Z : F}
open Torus.Chain.Canopy Torus.Chain.Canopy.Last
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Orders
variable {α β γ ξ η δ : F}

variable {u v w : Place}

theorem Both.outsideCount (T:Both z i l) (I:label z i h α=A) (P:¬seen z i B)
    (Q:B-A=ρ*(l-i)) :
    189≤rowCost (rate z 3 ρ ⟨i,h,α⟩ 0) l := by
  apply rowCount T.swap P
  intro c t J
  apply le_of_eq
  symm
  refine pay (z:=z) (u:=⟨i,h,α⟩) (v:=⟨l,c,t⟩) (a:=4) (b:=4) (x:=0)
    (ρ:=ρ) (j:=0) (d:=3) (s:=l-i) (Or.inl ⟨rfl,rfl,T.diff⟩)
    (T.toPair.between rfl rfl (by decide) (by decide)) (T.toPair.base rfl)
    (T.toPair.flip.base rfl) (by decide) (by decide) (by decide) ?_
  change label z l c t-label z i h α = ρ*(l-i)
  rw [I,J,Q]

theorem impossible (T:Both z i l) : False := by
  obtain ⟨A,P⟩:=T.flank.missing
  obtain ⟨B,Q⟩:=T.swap.flank.missing
  obtain ⟨h,c,k,N,_,_,U,V₀,_⟩:=T.split P
  have E:B≠A:=by
    obtain ⟨α,_,_,I,_⟩:=T.repeats U P
    exact fun L₁=>Q ⟨h,α,I.trans L₁.symm⟩
  let r:=(B-A)/(l-i)
  have D₀:l-i≠0:=sub_ne_zero.mpr T.diff
  have R₀:r≠0:=div_ne_zero (sub_ne_zero.mpr E) D₀
  obtain ⟨α,β,I,J,K⟩:=T.flank.align P U V₀ (T.repeats U P) (T.repeats V₀ P) r
  let u:=Place.mk i h α
  have B₀:=T.flank.inside U V₀ N I J K
  have B₁:=T.outsideCount I Q (ρ:=r) (div_mul_cancel₀ _ D₀).symm
  have B₂:=pairSum (rowCost (rate z 3 r u 0)) T.diff.symm
  have W₀:81+189≤243:=(Nat.add_le_add B₀ B₁).trans (B₂.trans (limit T.H u (by decide) R₀ 3))
  omega

theorem row729 (H:Feasible 3 6 14 z) (M:Active (root 3 z)) (N:l≠i)
    (E:root 3 z l=root 3 z i) :
    ∃r:F,(r=i ∨ r=l) ∧ ∃h:F,∀k:F,k≠h → ∀α β:F,label z r k α=label z r k β := by
  have T:=initial H M N E
  have V:¬repeatedly z i ∨ ¬repeatedly z l:=
    or_iff_not_imp_left.mpr (fun L₀ R₀=>impossible ⟨T,not_not.mp L₀,R₀⟩)
  have W (r:F) (P:¬repeatedly z r) : ∃h:F,∀k:F,k≠h → ∀α β:F,label z r k α=label z r k β := by
    unfold repeatedly at P
    push Not at P
    obtain ⟨h,D₀⟩:=P
    exact ⟨h,fun k K α β=>Classical.byContradiction (fun U=>D₀ k K ⟨α,β,U⟩)⟩
  rcases V with L₀|R₀
  · exact ⟨i,Or.inl rfl,W _ L₀⟩
  exact ⟨l,Or.inr rfl,W _ R₀⟩

end

end Torus.Pencil.Arbor.Depth.AnchorPair
