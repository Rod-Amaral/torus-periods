import TorusFiveArborAnchorPairRepeat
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

def faces (z:ℕ→ℤ) (i A:F) := ∀B:F,B≠A → seen z i B

theorem Flank.drop (T:Flank z i l) (U:varying z i h) (N:α≠β)
    (I:label z i h α=A) (_J:label z i h β=A) (S:faces z l A) :
    ¬Tie z ⟨i,h,α⟩ ⟨i,h,β⟩ 5 := by
  intro K
  let u:=Place.mk i h α
  let v:=Place.mk i h β
  have E:v.last z≠u.last z:=fun C₀=>T.apart U N (K.next C₀)
  let r:=(v.last z-u.last z)/(β-α)
  have P₀:β-α≠0:=sub_ne_zero.mpr N.symm
  have R₀:r≠0:=div_ne_zero (sub_ne_zero.mpr E) P₀
  let B:=A+r*(l-i)
  have D₀:B≠A:=by
    exact fun L₁=>mul_ne_zero R₀ (sub_ne_zero.mpr T.diff)
      (add_left_cancel (L₁.trans (add_zero A).symm))
  obtain ⟨c,γ,W₀⟩:=S B D₀
  let w:=Place.mk l c γ
  have B₀:rate z 3 r u 0 v = 243 :=
    pay (z:=z) (u:=u) (v:=v) (x:=0) (a:=7) (b:=7) (ρ:=r) (d:=3) (j:=2) (s:=β-α) (Or.inr (Or.inr ⟨rfl,rfl,N.symm,rfl,rfl⟩)) K
      (fixedMore T.H (T.silent U α)) (fixedMore T.H (T.silent U β))
      (by decide) (by decide) (by decide) (div_mul_cancel₀ _ P₀).symm
  have B₁:rate z 3 r u 0 w = 27 := by
    refine pay (z:=z) (u:=u) (v:=w) (d:=3) (x:=0) (a:=4) (b:=4) (ρ:=r) (j:=0) (s:=l-i) (Or.inl ⟨rfl,rfl,T.diff⟩)
      (T.toPair.between rfl rfl (by decide) (by decide))
      (T.toPair.base rfl) (T.toPair.flip.base rfl) (by decide) (by decide) (by decide) ?_
    change label z l c γ-label z i h α = r*(l-i)
    rw [W₀,I]
    exact add_sub_cancel_left _ _
  have K₀:= (two (rate z 3 r u 0) (show v≠w from fun W₁=>T.diff (congrArg Place.row W₁.symm))).trans
    (limit T.H u (by decide) R₀ 3)
  omega

theorem Flank.missing (T:Flank z i l) : ∃A:F, ¬seen z l A := by
  by_contra! R₀
  obtain ⟨h,_,U⟩:=T.left 0
  obtain ⟨A,α,β,N,I,J⟩:=T.toPair.repeatAt h
  exact T.drop U N I J (fun B _=>R₀ B) (T.fromOther U U I J (R₀ A))

end

end Torus.Pencil.Arbor.Depth.AnchorPair
