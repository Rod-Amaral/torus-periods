import TorusFiveArborNarrowWindow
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

theorem scale (H:Lip p z) (K:Prefix p (m+2) (d+1) z)
    (i:F) (X:x<p^(m+1)):
    (∑r∈units p,load (m+2) d r z (put i x))=p*(∑r∈units p,load (m+1) d r (child z i) x):=by
  rw [mul_sum]
  exact sum_congr rfl fun r R=>by rw [load_step H,noDebit K X (mem_units.mp R) i,zero_add]

theorem Need.down (D:Need p (m+1) z) (H:Lip p z)
    (K:Prefix p (m+2) 3 z) (i:F):Need p m (child z i):=by
  intro x X
  have U:=D _ (put_lt i X)
  unfold useU at U ⊢
  rw [scale H (K.lower (by decide:0+1≤3)) i X,scale H (K.lower (by decide:1+1≤3)) i X,
    load_step H _ 2,noDebit K X one_ne_zero i,zero_add,←mul_add,←mul_add,pow_succ',
    mul_left_comm (p-1)] at U
  exact Nat.le_of_mul_le_mul_left U (prime p).pos

end Torus.Pencil.Arbor.Depth.Narrow
