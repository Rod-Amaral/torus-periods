import TorusFiveArborSeedCount
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

open Torus.Pencil.Arbor Torus.Pencil.Arbor.Depth

namespace Digit

theorem rectangle (H:Feasible 3 (m+1) (m+1+(c+m)+1) z)
    (K:Prefix 3 (m+1) t z) (B:t+b=m+c):
    3+2*(m+1)<4*3^(3*b+4):=by
  have U:=(count H K (early H) B).1
  have D:Feasible 3 (m+1) (m+1+(b+t)+1) z:=by rw [show b+t=c+m by omega];exact H
  have P:=payout (by decide) D (asTogether K) (S:=hits m t z) (filter_subset _ _)
    (fun _ X=>(mem_filter.mp X).2) U
  change 3+(m+1)*2<4*3^(2*b+1)*3^(b+3) at P
  rw [mul_assoc,←pow_add,show 2*b+1+(b+3)=3*b+4 by omega,mul_comm (m+1) 2] at P
  exact P

theorem prefix_bound (H:Feasible 3 (m+1) (2*(m+1)+c) z)
    (K:Prefix 3 (m+1) t z):
    t≤m+c ∧ 3+2*(m+1)<4*3^(3*(m+c-t)+4):=by
  rw [show 2*(m+1)+c=m+1+(c+m)+1 by omega] at H
  have B:=bound (early H) H.lip K
  exact ⟨B,rectangle H K (by omega)⟩

theorem constant_prefix (H:Feasible 3 (m+1) (2*(m+1)+c) z)
    (K:Prefix 3 (m+1) m z):3+2*(m+1)<4*3^(3*c+4):=by
  simpa only [Nat.add_sub_cancel_left] using (prefix_bound H K).2

theorem impossible (H:Feasible 3 (m+1) (2*(m+1)+c) z)
    (M:4*3^(3*(k+c)+4)≤3+2*(m+1)):
    ¬Prefix 3 (m+1) (m-k) z:=by
  intro K
  have U:=(prefix_bound H K).2
  have V:3^(3*(m+c-(m-k))+4)≤3^(3*(k+c)+4):=Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Digit

end Three

end Last

end Torus.Chain.Canopy
