import TorusFiveArborReserveBound
namespace Torus.Pencil.Arbor.Depth.Reserve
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

theorem half_cost (t:ℕ):
    Torus.PrimeBudget.cost 3 (t+1) (3^(t+1)/2)=(t+1)*3^t:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have H:3^(t+1)%2=1:=Nat.odd_iff.mp ((by decide:Odd 3).pow)
    rw [Torus.PrimeBudget.cost,pow_succ' 3 (t+1),show 3*3^(t+1)/2/3=3^(t+1)/2 by omega,
      ih,show (t+1+1)*3^(t+1)=(t+1)*3^(t+1)+3^(t+1) by ring]
    have K:(t+1)*3^(t+1)=3*((t+1)*3^t):=by rw [pow_succ'];ring
    omega

theorem majority (H:Feasible 3 (k+1+t+1) (2*(k+1+t+1)+c) z)
    (T:Tint 3 (k+1+t+1) t z f)
    (G:Gain (k+1+t+1) (t+1) z f A) (N:3^(k+1+t+1)≤2*groupSize 3 (k+1+t+1) f A):
    3*t+penalty k≤6*c:=by
  by_contra! L
  have P:3*((2*c+1)*3^t)<3*Torus.PrimeBudget.cost 3 (t+1) (3^(t+1)/2)+penalty k*3^t:=by
    rw [half_cost,←mul_assoc,←mul_assoc,←add_mul]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have E:=limit H T G P
  have K:3^(t+1)%2=1:=Nat.odd_iff.mp ((by decide:Odd 3).pow)
  have R:=Nat.mul_lt_mul_of_pos_left (by omega:2*(3^(t+1)/2)<3^(t+1))
    (Nat.pow_pos (by decide:0<3) (n:=k+1))
  rw [mul_left_comm _ 2,←pow_add,←add_assoc] at R
  omega

theorem woven (H:Feasible 3 (k+1+t+1) (2*(k+1+t+1)+c) z)
    (T:Tint 3 (k+1+t+1) t z f)
    (S:Woven (k+1) A B t f) (N:A≠B):
    t+(if k=0 then 1 else 2)≤2*c:=by
  have K:=(S.binary N H T).total N
  suffices M:3*t+penalty k≤6*c by
    unfold penalty at M
    split <;> split at M <;> omega
  by_cases P:3^(k+1+t+1)≤2*groupSize 3 (k+1+t+1) f A
  · exact majority H T (woven_gain H T S N) P
  exact majority H T (woven_gain H T S.flip N.symm) (by omega)
end Torus.Pencil.Arbor.Depth.Reserve
