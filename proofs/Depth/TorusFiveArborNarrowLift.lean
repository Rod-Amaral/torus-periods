import TorusFiveArborNarrowFirst
namespace Torus.Pencil.Arbor.Depth.Narrow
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
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

theorem grid (K:Prefix p 2 1 z) (W:solid p 0 z 0):Prefix p 2 2 z:=by
  intro x X y Y
  apply equal_tint (K x X y Y)
  obtain ⟨u,U,i,rfl⟩:=split_slot X
  obtain ⟨v,V,j,rfl⟩:=split_slot Y
  obtain ⟨x₀,L,k,rfl⟩:=split_slot U
  obtain ⟨y₀,T,l,rfl⟩:=split_slot V
  rw [show x₀=0 by rw [pow_zero] at L;omega,show y₀=0 by rw [pow_zero] at T;omega]
  exact W l k j i

theorem clear (O:2<p) (H:Feasible p (m+3) n z) (K:Prefix p (m+3) (m+2) z)
    (D:Need p (m+2) z) (X:x<p^(m+1)):¬solid p (m+1) z x:=by
  induction m generalizing z x with
  | zero=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    rw [show u=0 by rw [pow_zero] at U;omega,solid_put]
    exact fun V=>mustSplit O H K D i (grid (K.down H.lip i) V)
  | succ m ih=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    rw [solid_put]
    exact ih ((H.raise_height (Nat.le_succ n)).restrict i) (K.down H.lip i)
      (D.down H.lip (K.lower (by omega)) i) U

theorem no_constant (O:2<p) (H:Feasible p (m+2) (2*(m+2)+1) z)
    (K:Prefix p (m+2) (m+1) z) (X:x<p^m):¬solid p m z x:=by
  cases m with
  | zero=>
    rw [show x=0 by rw [pow_zero] at X;omega]
    exact fun V=>not_quiet O ⟨H.lip,H.free⟩ (quiet_prefix H.lip (grid K V))
  | succ m=>exact clear O H K (need H) X

end Torus.Pencil.Arbor.Depth.Narrow
