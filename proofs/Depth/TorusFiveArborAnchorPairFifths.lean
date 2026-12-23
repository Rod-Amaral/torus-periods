import TorusFiveArborAnchorPairPalette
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

def fifth (z:ℕ→ℤ) (i h t:F) := (Place.mk i h t).next z

theorem Flank.fifths (T:Flank z i l) (U:varying z i h) (P:¬seen z l A) (Q:twice z i h A) :
    ∃α β:F, α≠β ∧ label z i h α=A ∧ label z i h β=A ∧ fifth z i h α≠fifth z i h β := by
  obtain ⟨α,β,N,I,J⟩:=Q
  refine ⟨α,β,N,I,J,?_⟩
  have K:Tie z ⟨i,h,α⟩ ⟨i,h,β⟩ 3:=T.toPair.within rfl rfl (by decide) (by decide)
  obtain ⟨k,V₀⟩:=T.right
  have S:faces z l A:=fun _ B₀=>⟨k,bothColors P V₀ B₀⟩
  exact fun E=>T.drop U N I J S ((K.next (J.trans I.symm)).next E.symm)

theorem Both.privateRay (T:Both z i l) (U:varying z i h) (P:¬seen z l A) :
    ∃r:F,r≠0 ∧ ∀c:F,c≠h → ∀γ:F, label z i c γ≠A+r*(c-h) := by
  obtain ⟨α,β,N,I,J,E⟩:=T.flank.fifths U P (T.repeats U P)
  let r:=(fifth z i h β-fifth z i h α)/(β-α)
  have D₀:β-α≠0:=sub_ne_zero.mpr N.symm
  have R₀:r≠0:=div_ne_zero (sub_ne_zero.mpr E.symm) D₀
  refine ⟨r,R₀,?_⟩
  intro c C₀ γ W₀
  let u:=Place.mk i h α
  let v:=Place.mk i h β
  let w:=Place.mk i c γ
  have K:Tie z u v 3:=T.toPair.within rfl rfl (by decide) (by decide)
  have B₀:rate z 2 r u 0 v = 243 :=
    pay (z:=z) (u:=u) (v:=v) (x:=0) (a:=7) (b:=7) (ρ:=r) (d:=2) (j:=2) (s:=β-α) (Or.inr (Or.inr ⟨rfl,rfl,N.symm,rfl,rfl⟩)) (K.next (J.trans I.symm))
      (fixedMore T.H (T.flank.silent U α)) (fixedMore T.H (T.flank.silent U β))
      (by decide) (by decide) (by decide) (div_mul_cancel₀ _ D₀).symm
  have B₁:rate z 2 r u 0 w = 81 := by
    refine pay (z:=z) (u:=u) (v:=w) (d:=2) (x:=0) (a:=4) (b:=4) (ρ:=r) (j:=1) (s:=c-h) (Or.inr (Or.inl ⟨rfl,rfl,C₀,rfl⟩))
      (T.toPair.within rfl rfl (by decide) (by decide))
      (T.toPair.base rfl) (T.toPair.base rfl) (by decide) (by decide) (by decide) ?_
    change label z i c γ-label z i h α = r*(c-h)
    rw [W₀,I]
    exact add_sub_cancel_left _ _
  have K₀:= (two (rate z 2 r u 0) (show v≠w from fun W₁=>C₀ (congrArg Place.part W₁.symm))).trans
    (limit T.H u (by decide) R₀ 2)
  omega

end

end Torus.Pencil.Arbor.Depth.AnchorPair
