import TorusFiveArborTangentReduction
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
variable {q₁ q₂ : ℕ→Prop}

noncomputable def long (m:ℕ) (z:ℕ→ℤ):Finset ℕ:=
  (range (5^m)).filter (Good 5 m m z)

noncomputable def fixed (m:ℕ) (z:ℕ→ℤ):Finset ℕ:=
  (range (5^m)).filter (fun x=>¬Torus.Tree.Active (paint 5 m z x))

theorem count (H:Feasible 5 (m+1) n z) (K:Prefix 5 (m+1) m z):
    5^m≤125*(long m z).card+625*(fixed m z).card:=by
  have B:=reduction (b:=3) H K (by
    have V:=card_le_univ (colors m (paint 5 m z))
    rw [ZMod.card] at V
    exact V)
  have D:hits 5 m z=(long m z).card+(fixed m z).card*5:=by
    simp only [hits,tally,points,long,fixed,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one]
  rw [D] at B
  omega

theorem height (H:Feasible 5 (m+1) (2*(m+1)+b) z) (K:Prefix 5 (m+1) m z)
    (Q:5^m≤d*(long m z).card):
    5+4*(m+1)<4*d*5^(b+3):=by
  rw [show 2*(m+1)+b=m+1+(b+m)+1 by omega] at H
  have V:=Three.payout (by decide) H (asTogether K) (S:=long m z) (filter_subset _ _)
    (fun _ X=>(mem_filter.mp X).2) Q
  rw [mul_comm 4 (m+1)]
  exact V

theorem mixed (H:Feasible 5 (m+1) (2*(m+1)+b) z) (K:Prefix 5 (m+1) m z)
    (U:∀x<5^m,Torus.Tree.Active (paint 5 m z x)):
    5+4*(m+1)<4*5^(b+6):=by
  have E:fixed m z=∅:=by
    apply eq_empty_of_forall_notMem
    intro x X
    exact (mem_filter.mp X).2 (U x (mem_range.mp (mem_filter.mp X).1))
  have D:=count H K
  rw [E,card_empty,mul_zero,add_zero] at D
  have V:=height H K D
  rw [show b+6=3+(b+3) by omega,pow_add _ 3,←mul_assoc]
  exact V

theorem rare (H:Feasible 5 (m+1) (2*(m+1)+b) z) (K:Prefix 5 (m+1) m z)
    (U:1250*(fixed m z).card≤5^m):
    5+4*(m+1)<8*5^(b+6):=by
  have D:=height (d:=250) H K (by have:=count H K;omega)
  rw [show b+6=3+(b+3) by omega,pow_add _ 3,←mul_assoc]
  exact D

end Torus.Pencil.Arbor.Depth.Tangent
