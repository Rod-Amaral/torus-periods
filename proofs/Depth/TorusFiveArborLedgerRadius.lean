import TorusFiveArborLedgerScale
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

theorem radius (O:2<p) (H:Feasible p (m+1) (2*(m+1)+(c+1)) z)
    (B:Short p (m+1) (m+1+c+1) z) (M:Active (root p z)) (D:c≤b) (J:b≤m)
    (L:∀t:ℕ,m+2-b≤t → t≤m+1 → 2*t+(c+1)≤heightIndex p t):
    p+2*(b-c)*(p-1)≤p^(m+c-b+2):=by
  obtain ⟨i,l,N,C⟩:=H.duplicate O
  have R:=matchAtHeight O H B M N C J L
  obtain ⟨E,W,T,Y⟩:=combined R N
  have Q:=scale (s:=m+c-b) (y:=b-c) H B W T (by omega) (by omega)
  rw [Y] at Q
  have Z:2*(p+(b-c)*(p-1))≤p^(m+c-b+2)+p:=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (prime p).pos (n:=m))
    rw [mul_comm 2 (p+_), mul_assoc (p+_)]
    apply Q.trans
    exact le_of_eq (by
      rw [pow_succ' _ m,pow_add _ (m+c-b) 2]
      have V:p^(m+c-b)*p^(b-c)=p^m:=by rw [←pow_add,show m+c-b+(b-c)=m by omega]
      linear_combination p*V)
  nlinarith

end Torus.Pencil.Arbor.Depth.Ledger
