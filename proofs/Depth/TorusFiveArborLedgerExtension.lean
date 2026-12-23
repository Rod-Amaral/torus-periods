import TorusFiveArborLedgerBound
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

theorem joined (O:2<p) (H:Feasible p (m+1) (2*(m+1)+1) z)
    (B:Short p (m+1) (m+1+1) z) :
    ∃w:ℕ→ℤ,Feasible p (m+2) (2*(m+2)+1) w ∧
    ∀x<p^(m+1),w x ≡ z x [ZMOD (p:ℤ)^(m+1)]:=by
  obtain ⟨v,V⟩:=attained p (by decide:0<1)
  rw [onePrice O] at V
  rw [two_mul] at H
  refine ⟨Torus.Chain.join p (m+1) (m+1+1) z v,?_,?_⟩
  · rw [show 2*(m+2)+1=(m+1)+(m+1)+1+1+1 by omega]
    exact prepend H B (b:=1) V (by decide)
  intro x X
  have E:=leading (a:=m+1) (d:=m+1+1) (z:=z) (w:=v) (p:=p) x
  rw [Nat.mod_eq_of_lt X] at E
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (by omega)) E

theorem root_eq (P₀:∀x<p^(m+1),w₀ x ≡ z x [ZMOD (p:ℤ)^(m+1)]):
    root p w₀=root p z:=by
  funext i
  have X:i.val<p^(m+1):=(ZMod.val_lt i).trans_le (Nat.le_self_pow (by omega) _)
  unfold root
  rw [ZMod.intCast_eq_intCast_iff]
  exact Int.ModEq.of_dvd (dvd_pow_self _ (by omega:m+1≠0)) (P₀ _ X)

theorem reunion (O:2<p) (H:Feasible p (m+1) (2*(m+1)+1) z)
    (B:Short p (m+1) (m+1+1) z) (M:Active (root p z)) (N:l≠i)
    (C:root p z l=root p z i):
    Match p m (m+1) z i l:=by
  obtain ⟨w,W,U⟩:=joined O H B
  rw [←root_eq U] at M C
  have R:=equal_prefix (b:=m) O W M N C (by omega) (fun _ _ _=>odd_index (by omega) O)
  intro x X y Y
  have L:=Nat.pow_le_pow_right (prime p).pos (Nat.le_succ m)
  have D:=Int.modEq_iff_dvd.mpr (R _ (X.trans_le L) _ (Y.trans_le L))
  exact Int.modEq_iff_dvd.mp (((U _ (put_lt i X)).symm.trans D).trans (U _ (put_lt l Y)))

end Torus.Pencil.Arbor.Depth.Ledger
