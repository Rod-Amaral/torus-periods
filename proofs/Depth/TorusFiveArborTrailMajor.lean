import TorusFiveArborTrailBound
namespace Torus.Pencil.Arbor.Depth.Trail
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}
open Torus.Pencil.Arbor.Depth.Lens

open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.Reserve

theorem strong_major (H:Feasible 3 (k+1+t+1) (2*(k+1+t+1)+c) z)
    (T:Tint 3 (k+1+t+1) t z f)
    (G:Path (k+1) (t+1) (t+1) z f A) (N:3^(k+1+t+1)≤2*groupSize 3 (k+1+t+1) f A):
    3*t+penalty k≤6*c:=by
  by_contra! L
  have P:3*((2*c+1)*3^t)<3*Torus.PrimeBudget.cost 3 (t+1) (3^(t+1)/2)+penalty k*3^t:=by
    rw [half_cost,←mul_assoc,←mul_assoc,←add_mul]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have E:=strong_max H T G P
  have K:3^(t+1)%2=1:=Nat.odd_iff.mp ((by decide:Odd 3).pow)
  have R:=Nat.mul_lt_mul_of_pos_left (by omega:2*(3^(t+1)/2)<3^(t+1))
    (Nat.pow_pos (by decide:0<3) (n:=k+1))
  rw [mul_left_comm _ 2,←pow_add,←add_assoc] at R
  omega



theorem plain_major (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (J:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Path k (t+1) (t+1) z f A) (N:3^(k+t+1)≤2*groupSize 3 (k+t+1) f A):
    t≤2*c:=by
  by_contra! L
  have P:(2*c+1)*3^t<Torus.PrimeBudget.cost 3 (t+1) (3^(t+1)/2):=by
    rw [half_cost]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have E:=plain_max H J T G P
  have K:3^(t+1)%2=1:=Nat.odd_iff.mp ((by decide:Odd 3).pow)
  have R:=Nat.mul_lt_mul_of_pos_left (by omega:2*(3^(t+1)/2)<3^(t+1))
    (Nat.pow_pos (by decide:0<3) (n:=k))
  rw [mul_left_comm _ 2,←pow_add,←add_assoc] at R
  omega

end Torus.Pencil.Arbor.Depth.Trail
