import TorusFiveArborTangentRoute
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

theorem triples (P:5≤p) (Y: (colors m g).card≤2) (X:x<p^m):
    ∃A:F,∃α β γ:F, g x α=A ∧ g x β=A ∧ g x γ=A ∧ α≠β ∧ α≠γ ∧ β≠γ:=by
  by_contra! L
  have B:∀A:F,(univ.filter (fun α=>g x α=A)).card≤2:=by
    intro A
    by_contra! V
    obtain ⟨α,U,β,J,γ,K,N,M,W⟩:=two_lt_card.mp V
    exact W (L A α β γ (mem_filter.mp U).2 (mem_filter.mp J).2 (mem_filter.mp K).2 N M)
  have D:=sum_le_sum (s:=colors m g) (fun A _=>B A)
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (by exact fun α _=>present X g α),
    card_univ,ZMod.card,sum_const,smul_eq_mul] at D
  omega

theorem flip (D:Full p m t z ρ x y) : Full p m t z ρ y x:=by
  constructor
  · rw [←neg_sub]
    simpa only [Exact,dvd_neg] using D.1
  simpa only [matchAt,neg_sub,←mul_neg] using (Int.ModEq.neg D.2)

theorem separate (H:Feasible p (m+1) n z) (X:x<p^m) (R:ρ≠0) (N:β≠γ)
    (B:Full p m d z ρ (slot p m x α) (slot p m x β))
    (C:Full p m d z σ (slot p m x α) (slot p m x γ)):ρ≠σ:=by
  rintro rfl
  exact B.alone H (slot_lt X _) (slot_lt X _) (slot_lt X _)
    ((slot_inj (prime p).pos x m).ne N.symm) (.inl R) ⟨m,by omega,C⟩

end Torus.Pencil.Arbor.Depth.Tangent
