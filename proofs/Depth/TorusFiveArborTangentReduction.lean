import TorusFiveArborTangentFree
namespace Torus.Pencil.Arbor.Depth.Tangent
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {a₁ r₁ : ZMod p → ZMod p}
local instance : Fact (Nat.Prime 5):=⟨by decide⟩
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
local notation "V5"=>ZMod 5
variable {G:ℕ→ZMod 5→ZMod 5}
variable {q₁ q₂ : ℕ→Prop}

theorem reduction (H:Feasible 5 (m+1) n z) (K:Prefix 5 (m+1) m z)
    (L:(colors m (paint 5 m z)).card≤b+2):
    5^m≤5^b*hits 5 m z:=by
  induction m generalizing z b with
  | zero=>
    have H₀:=Good.start H (by decide) (x:=0) (by decide)
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity))
    simp [hits,tally,points,H₀]
  | succ m ih=>
    let g₀:=paint 5 (m+1) z
    have B (i:V5) (d:ℕ) (Q:(layout m g₀ i).card≤d+2):
        5^m≤5^d*hits 5 m (child z i):=by
      unfold layout g₀ at Q
      rw [Three.branch_eq] at Q
      exact ih ((H.raise_height (Nat.le_succ n)).restrict i) (K.down H.lip i) Q
    by_cases D:∀i:V5,2≤(layout m g₀ i).card
    · by_cases T:∀i:V5,¬marked m g₀ i
      · exact collect H K T (fun i=>B i b ((card_le_card (shrinks i)).trans L))
      push Not at T
      obtain ⟨i,U⟩:=T
      have W:=loss_budget D U
      change (colors (m+1) g₀).card≤b+2 at L
      cases b with
      | zero=>omega
      | succ b=>
        by_cases R:∀i:V5,3≤(layout m g₀ i).card
        · obtain ⟨j,J,V⟩:=route R ⟨i,U⟩
          exact single H K J (B j b (by omega))
        push Not at R
        obtain ⟨l,Q⟩:=R
        obtain ⟨j,J,V⟩:=pairBranch D ⟨l,by omega⟩
        have A:=usingPair (by decide) H K J.le V
        rw [pow_succ',pow_succ' _ b,mul_assoc]
        exact Nat.mul_le_mul_left 5 (A.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    push Not at D
    obtain ⟨i,U⟩:=D
    exact (flat (g:=g₀) (i:=i) (by omega)).trans (Nat.le_mul_of_pos_left _ (by positivity))

end Torus.Pencil.Arbor.Depth.Tangent
