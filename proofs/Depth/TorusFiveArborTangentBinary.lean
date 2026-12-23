import TorusFiveArborTangentCount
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

theorem binary (L:(colors m g).card≤2):
    p^m≤tally m g (fun x=>¬Blocked m g x):=by
  induction m generalizing g with
  | zero=>simp [tally,points,Blocked]
  | succ m ih=>
    by_cases D:∀i:F,2≤(layout m g i).card
    · rw [by_row,show p^(m+1)=∑_i:F,p^m by simp [pow_succ',ZMod.card]]
      apply sum_le_sum
      intro i _
      have U:¬marked m g i:=fun W=>by have:=loss_budget D W;omega
      exact (ih (g:=sprig g i) ((card_le_card (shrinks i)).trans L)).trans
        (carry (fun _ X V Q=>V (inside X U Q)))
    push Not at D
    obtain ⟨i,I⟩:=D
    exact flat (i:=i) (by omega)

noncomputable def hits (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ):ℕ:=
  tally m (paint p m z) (Good p m m z)

theorem usingPair (P₀:5≤p) (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (L:(layout m (paint p (m+1) z) i).card≤2)
    (W:∀A:F,(rays (layout m (paint p (m+1) z)) i A).card≤2):
    p^m≤hits p (m+1) z:=by
  exact (binary L).trans ((carry (i:=i) (fun _ X U=>triangle P₀ H K X U L W)).trans (only i))

end Torus.Pencil.Arbor.Depth.Tangent
