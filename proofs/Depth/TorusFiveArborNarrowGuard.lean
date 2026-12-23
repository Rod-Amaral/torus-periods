import TorusFiveArborNarrowTop
import TorusFiveArborBarrierShut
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

theorem sameDigit (D:(p:ℤ)^(m+1)∣z y-z x):
    tint p m z y=tint p m z x:=by
  obtain ⟨u,Q,V⟩:=tint_diff ((pow_dvd_pow _ (Nat.le_succ m)).trans D)
  rw [pow_succ,Q] at D
  have E:=(mul_dvd_mul_iff_left (pow_ne_zero m (Int.natCast_ne_zero.mpr (prime p).ne_zero))).mp D
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd u p).mpr E] at V
  exact sub_eq_zero.mp V.symm

def Guard (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):Prop :=
  ∀y<p^m,∀j<m,∀r:ZMod p,r≠0→Shift p j x y r→∀β:ZMod p,
    ¬(p:ℤ)^(j+(m+1))∣z (slot p m y β)-z (slot p m x 0)

theorem guard (O:2<p) (H:Feasible p (m+1) (2*(m+1)+1) z) (X:x<p^m)
    (W:complete p m z x):Guard p m z x:=by
  intro y Y j J r R Q β T
  let d:=j+(m+1)
  let a:=slot p m x 0
  let b:=slot p m y β
  let s:=(tint p d z b-tint p d z a)/r
  obtain ⟨u,v,G⟩:=allLast O H X W s
  have I:b≠slot p m x v:=by
    intro E
    have Z:=slot_same Y X (α:=β) (β:=v) (by change b=slot p m x v at E; unfold Same;rw [show slot p m y β=slot p m x v from E];simp)
    exact (Q.exact R).2 (by simp [Z])
  have U:(p:ℤ)^(d+1)∣z (slot p m x u)-z a:=
    (pow_dvd_pow _ (by dsimp only [d];omega:d+1≤m+(m+1))).trans (W.2 0 u)
  have V:(p:ℤ)^d∣z b-z (slot p m x u):=by
    have Z:=dvd_sub T ((pow_dvd_pow _ (Nat.le_succ d)).trans U)
    rw [sub_sub_sub_cancel_right] at Z
    exact Z
  apply G.alone H (slot_lt X _) (slot_lt X _) (slot_lt Y _) I (.inr (by omega))
  apply (Q.slots J u β).meets R (by omega) V
  change tint p d z b=tint p d z (slot p m x u)+s*r
  rw [sameDigit U]
  unfold s
  rw [div_mul_cancel₀ _ R]
  ring

end Torus.Pencil.Arbor.Depth.Narrow
