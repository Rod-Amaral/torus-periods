import TorusFiveArborAnchorPairRow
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

theorem matchPair (a b c d t:F) (P:a≠b) (Q:c≠d) :
    c-a=t ∨ d-a=t ∨ c-b=t ∨ d-b=t := by
  by_contra! L₀
  obtain ⟨C₀,D₀,E₀,F₀⟩:=L₀
  have E₁ : ∀u:F, u≠a+t → u≠b+t → u=c := by
    intro u J K
    have V₀:c≠a+t:=by intro E;apply C₀;rw [E];ring
    have V₁:c≠b+t:=by intro E;apply E₀;rw [E];ring
    exact leftOver (fun N=>P (add_right_cancel N)) J K V₀ V₁
  exact Q (E₁ d (by intro E;apply D₀;rw [E];ring)
    (by intro E;apply F₀;rw [E];ring)).symm

theorem Flank.align (T:Flank z i l) (P:¬seen z l A) (U:varying z i h) (V₀:varying z i c)
    (I₀:twice z i h A) (J₀:twice z i c A) (r:F) :
    ∃ α β:F,label z i h α=A ∧ label z i c β=A ∧
      fifth z i c β-fifth z i h α=r*(c-h) := by
  obtain ⟨α,β,_,I,J,L₀⟩:=T.fifths U P I₀
  obtain ⟨γ,δ,_,K,Q,R₀⟩:=T.fifths V₀ P J₀
  rcases matchPair _ _ _ _ (r*(c-h)) L₀ R₀ with E|E|E|E
  · exact ⟨α,γ,I,K,E⟩
  · exact ⟨α,δ,I,Q,E⟩
  · exact ⟨β,γ,J,K,E⟩
  exact ⟨β,δ,J,Q,E⟩

theorem Flank.inside (T:Flank z i l) (U:varying z i h) (V₀:varying z i c) (N:h≠c)
    (I:label z i h α=A) (J:label z i c β=A)
    (E:fifth z i c β-fifth z i h α=ρ*(c-h)) :
    81≤rowCost (rate z 3 ρ ⟨i,h,α⟩ 0) i := by
  let u:=Place.mk i h α
  let v:=Place.mk i c β
  have Q:Tie z u v 3:=T.toPair.within rfl rfl (by decide) (by decide)
  have B₀: rate z 3 ρ u 0 v = 81 :=
    pay (z:=z) (u:=u) (v:=v) (a:=7) (b:=7) (x:=0) (ρ:=ρ) (j:=1) (d:=3) (s:=c-h)
      (Or.inr (Or.inl ⟨rfl,rfl,N.symm,rfl⟩)) (Q.next (J.trans I.symm))
      (fixedMore T.H (T.silent U α)) (fixedMore T.H (T.silent V₀ β))
      (by decide) (by decide) (by decide) E
  exact B₀.ge.trans (rowAt _ v)

end

end Torus.Pencil.Arbor.Depth.AnchorPair
