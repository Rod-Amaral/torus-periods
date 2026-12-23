import TorusFiveArborPaletteCount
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

theorem palette_count (H:Feasible 3 (k+a+1) n z) (K:Prefix 3 (k+a+1) (k+a) z):
    3^a≤3*(catchRows (k+a) z).card+9*(flat k a (paint 3 (k+a) z)).card:=by
  have B:=feeAt_general (k:=k) (a:=a) H K
  unfold feeAt at B
  omega

theorem palette_limit (H:Feasible 3 (k+a+1) (k+a+1+(c+(k+a))+1) z)
    (K:Prefix 3 (k+a+1) (k+a) z)
    (Q:3*3^a+9*b*(flat k a (paint 3 (k+a) z)).card≤b*3^a):
    3+(k+a+1)*2<4*b*3^(k+c+3):=by
  have V:=Nat.mul_le_mul_left b (palette_count (k:=k) (a:=a) H K)
  have L:3^a≤b*(catchRows (k+a) z).card:=by
    rw [mul_add,mul_left_comm b 3,mul_left_comm b 9] at V
    rw [mul_assoc 9] at Q
    omega
  have R:3^(k+a)≤(3^k*b)*(catchRows (k+a) z).card:=by
    rw [pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ L
  have D:=payout (by decide) H (asTogether K) (filter_subset _ _)
    (fun _ X=>(mem_filter.mp X).2) R
  change 3+(k+a+1)*2<_ at D
  rw [show 4*(3^k*b)*3^(c+3)=4*b*3^(k+c+3) by rw [add_assoc k c 3,pow_add _ k];ring] at D
  exact D

theorem palette_sparse (H:Feasible 3 (k+a+1) (k+a+1+(c+(k+a))+1) z)
    (K:Prefix 3 (k+a+1) (k+a) z)
    (Q:36*(flat k a (paint 3 (k+a) z)).card≤3^a):
    3+(k+a+1)*2<16*3^(k+c+3):=by
  exact palette_limit (k:=k) (a:=a) (b:=4) H K (by omega)

theorem palette_all (H:Feasible 3 (k+a+1) (k+a+1+(c+(k+a))+1) z)
    (K:Prefix 3 (k+a+1) (k+a) z)
    (Q:∀u<3^a,varied k (portion a u (paint 3 (k+a) z))):
    3+(k+a+1)*2<12*3^(k+c+3):=by
  have B:flat k a (paint 3 (k+a) z)=∅:=by
    apply eq_empty_of_forall_notMem
    intro u U
    exact (mem_filter.mp U).2 (Q _ (mem_range.mp (mem_filter.mp U).1))
  exact palette_limit (k:=k) (a:=a) (b:=3) H K (by rw [B,card_empty];omega)

end Three

end Last

end Torus.Chain.Canopy
