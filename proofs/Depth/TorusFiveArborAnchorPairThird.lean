import TorusFiveArborAnchorPairFifths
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

theorem leftOver {a b c d:F} (N:a≠b) (M:c≠a) (Q:c≠b) (P:d≠a) (R₁:d≠b) : c=d := by
  apply (show c-a=d-a → c=d by intro E;exact sub_left_inj.mp E)
  exact (show ∀b c d:F,b≠0→c≠0→c≠b→d≠0→d≠b→c=d by decide)
    _ _ _ (sub_ne_zero.mpr N.symm) (sub_ne_zero.mpr M) (fun E=>Q (sub_left_inj.mp E))
      (sub_ne_zero.mpr P) (fun E=>R₁ (sub_left_inj.mp E))

theorem Both.whole (T:Both z i l) (P:¬seen z l A) : ∃k:F,∀γ:F,label z i k γ=A := by
  obtain ⟨B,M⟩:=T.swap.flank.missing
  obtain ⟨h,_,U⟩:=T.left 0
  obtain ⟨α,_,_,I,_⟩:=T.repeats U P
  have E:A≠B:=fun Q=>M ⟨h,α,I.trans Q⟩
  obtain ⟨C,V₀,V₁⟩:=(show ∀a b:F,∃c:F,c≠a ∧ c≠b by decide) A B
  obtain ⟨r,R₀,K⟩:=T.privateRay U P
  let k:=(C-A)/r+h
  have N:k≠h:=fun Q=>div_ne_zero (sub_ne_zero.mpr V₀) R₀
    (add_right_cancel (Q.trans (zero_add h).symm))
  have J:A+r*(k-h)=C:=by
    unfold k
    rw [add_sub_cancel_right,mul_div_cancel₀ _ R₀]
    ring
  refine ⟨k,fun γ=>?_⟩
  have L₀:=K _ N γ
  rw [J] at L₀
  exact leftOver V₁.symm (fun Q=>M ⟨k,γ,Q⟩) L₀ E V₀.symm

theorem varying.notAll (U:varying z i h) (K:∀γ:F,label z i c γ=A) : h≠c := by
  rintro rfl
  obtain ⟨γ,P⟩:=U.other A
  exact P (K γ)

theorem Both.split (T:Both z i l) (P:¬seen z l A) :
    ∃ h c k:F,h≠c ∧ h≠k ∧ c≠k ∧ varying z i h ∧ varying z i c ∧
      ∀γ:F,label z i k γ=A := by
  obtain ⟨k,K⟩:=T.whole P
  obtain ⟨h,N,U⟩:=T.left k
  obtain ⟨c,D₀,V₀⟩:=T.left h
  exact ⟨h,c,k,D₀.symm,N,V₀.notAll K,U,V₀,K⟩

end

end Torus.Pencil.Arbor.Depth.AnchorPair
