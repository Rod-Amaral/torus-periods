import TorusFiveArborLedgerJoint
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
variable {c s : ℕ}

theorem matchAtHeight (O:2<p) (H:Feasible p (m+1) (2*(m+1)+(c+1)) z)
    (B:Short p (m+1) (m+1+c+1) z) (M:Active (root p z)) (N:l≠i)
    (C:root p z l=root p z i) (J:b≤m)
    (L:∀t:ℕ,m+2-b≤t → t≤m+1 → 2*t+(c+1)≤heightIndex p t):
    Match p m (b+1) z i l:=by
  obtain ⟨w,W,U⟩:=attach c O H B
  rw [←root_eq U] at M C
  have R:=equal_prefix (b:=b) O W M N C (by omega) L
  intro x X y Y
  have D:=Nat.pow_le_pow_right (prime p).pos (Nat.le_succ m)
  have V:=Int.modEq_iff_dvd.mpr (R _ (X.trans_le D) _ (Y.trans_le D))
  have A₀ (x) (Y:x<p^(m+1)): w x≡z x [ZMOD (p:ℤ)^(b+1)]:=
    Int.ModEq.of_dvd (pow_dvd_pow _ (by omega)) (U _ Y)
  exact Int.modEq_iff_dvd.mp (((A₀ _ (put_lt i X)).symm.trans V).trans (A₀ _ (put_lt l Y)))

theorem scale (H:Feasible p (m+1) (2*(m+1)+(c+1)) z)
    (B:Short p (m+1) (m+1+c+1) z)
    (L:E⊆range (p^(m+1))) (K:Together p (b+1) z E)
    (D:y≤m+1) (R:s+(b+1)=m+1+c):
    (p+y*(p-1))*E.card≤p^s*(p*(p^(m+1)+p^y)):=by
  have P₁:Feasible p (m+1) (m+1+(s+(b+1)+0)+1) z:=by
    rw [show m+1+(s+(b+1)+0)+1=2*(m+1)+(c+1) by omega]
    exact H
  have A₀:Avoid (m+1) (s+(b+1)) z (0:F) E:=by rw [R];exact absence B L
  simpa only [Tall.budget,zero_mul,add_zero] using A₀.spread P₁ (by omega) L K D

end Torus.Pencil.Arbor.Depth.Ledger
