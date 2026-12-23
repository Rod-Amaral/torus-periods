import TorusFiveArborAnchorPairBoth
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

theorem bothColors (M:¬seen z i A) (U:varying z i h) (B₀:B≠A) :
    ∃α:F,label z i h α=B := by
  obtain ⟨x,y,N⟩:=U
  have E:label z i h x≠A:=fun P=>M ⟨h,x,P⟩
  have D:label z i h y≠A:=fun P=>M ⟨h,y,P⟩
  rcases (show ∀a b c d:F,a≠b→a≠c→b≠c→d≠c→a=d ∨ b=d by decide)
    _ _ _ _ N E D B₀ with Q|Q
  · exact ⟨x,Q⟩
  exact ⟨y,Q⟩

theorem Both.absent (T:Both z i l) (U:varying z i h) (P:twice z i h A) :
    ¬seen z l A := by
  obtain ⟨B,M⟩:=T.swap.flank.missing
  obtain ⟨k,K,V₀⟩:=T.left h
  have N:A≠B:=by
    obtain ⟨α,_,_,U₀,_⟩:=P
    exact fun W=>M ⟨h,α,U₀.trans W⟩
  obtain ⟨γ,G₀⟩:=bothColors M V₀ N
  exact fun J=>T.flank.unique U V₀ K P J γ G₀

theorem repeatedly.sees (M:repeatedly z i) (P:¬seen z i A) : faces z i A := by
  intro B Q
  obtain ⟨k,_,U⟩:=M 0
  exact ⟨k,bothColors P U Q⟩

theorem Both.repeats (T:Both z i l) (U:varying z i h) (P:¬seen z l A) :
    twice z i h A := by
  obtain ⟨B,Q⟩:=T.toPair.repeatAt h
  have E:B=A:=Classical.byContradiction fun N=>
    T.absent U Q (T.right.sees P B N)
  rwa [← E]

end

end Torus.Pencil.Arbor.Depth.AnchorPair
