import TorusFiveArborNarrowIsolate
import TorusFiveArborBarrierShut
import TorusFiveArborChainExtra
namespace Torus.Pencil.Arbor.Depth.Ledger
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
open Torus.Chain Torus.Chain.Canopy Torus.Pencil.Arbor.Depth.Narrow
variable {E:Finset ℕ} {w₀:ℕ→ℤ}

theorem absence (B:Short p a (d+1) z) (L:E⊆range (p^a)):
    Avoid a d z (0:F) E:=by
  rintro x X y Y ⟨j,J,U,V⟩
  apply B x (mem_range.mp (L X)) y (mem_range.mp (L Y)) _ J U
  simpa [matchAt,Int.modEq_zero_iff_dvd,show j+1+d=j+(d+1) by omega] using V

theorem limit (H:Feasible p (m+1) (2*(m+1)+1) z) (B:Short p (m+1) (m+1+1) z)
    (L:E⊆range (p^(m+1))) (K:Together p (m+1) z E):
    (p+m*(p-1))*E.card≤p*(p^(m+1)+p^m):=by
  have P₁:Feasible p (m+1) (m+1+(0+(m+1)+0)+1) z:=by
    rw [show m+1+(0+(m+1)+0)+1=2*(m+1)+1 by omega]
    exact H
  have A₀:Avoid (m+1) (0+(m+1)) z (0:F) E:=by rw [zero_add];exact absence B L
  have R:=A₀.spread P₁ (by omega) L K (Nat.le_succ m)
  simpa only [pow_zero,one_mul,Tall.budget,zero_mul,add_zero] using R

theorem price (H:Feasible p (m+1) (2*(m+1)+1) z) (B:Short p (m+1) (m+1+1) z)
    (L:E⊆range (p^(m+1))) (K:Together p (m+1) z E) (V:d*p^m≤E.card):
    (p+m*(p-1))*d≤p*(p+1):=by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (prime p).pos (n:=m))
  rw [mul_assoc,mul_assoc p (p+1),add_mul p 1,one_mul,←pow_succ']
  exact (Nat.mul_le_mul_left _ V).trans (limit H B L K)

end Torus.Pencil.Arbor.Depth.Ledger
