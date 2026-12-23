import TorusFiveArborTrailCost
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

theorem plain (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (J:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Path k (t+1) (t+1) z f A) (R:groupSize 3 (k+t+1) f A=3^k*a) (K:0<a):
    Torus.PrimeBudget.cost 3 (t+1) (a-1)≤(2*c+1)*3^t:=by
  obtain ⟨x,X,_,W⟩:=block_price (k:=k) (t:=t+1) H.lip G (blocks H.lip T A) R K (k+c-1)
  have Q:=late_limit (b:=k+c-1) (D:=t+1) H (by omega) X
  rw [←add_assoc k t 1,pow_succ' 3 (k+t),mul_left_comm (2*k) 3] at W
  rw [show 2*(k+c-1+1)+1=2*k+(2*c+1) by omega,add_mul] at Q
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide:0<3) (n:=k))
  rw [mul_left_comm _ (2*c+1),←pow_add]
  omega

theorem plain_max (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (J:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Path k (t+1) (t+1) z f A)
    (K:(2*c+1)*3^t<Torus.PrimeBudget.cost 3 (t+1) q):
    groupSize 3 (k+t+1) f A≤3^k*q:=by
  obtain ⟨a,E⟩:=(blocks H.lip T A).multiple
  rw [←add_assoc k t 1] at E
  rw [E]
  apply Nat.mul_le_mul_left
  by_contra! R
  have P:=plain H J T G E (by omega)
  have :=Torus.PrimeBudget.monotone (by decide:0<3) (t+1) (show q≤a-1 by omega)
  omega



theorem strong (H:Feasible 3 (k+1+t+1) (2*(k+1+t+1)+c) z)
    (T:Tint 3 (k+1+t+1) t z f)
    (G:Path (k+1) (t+1) (t+1) z f A) (R:groupSize 3 (k+1+t+1) f A=3^(k+1)*a) (K:0<a):
    3*Torus.PrimeBudget.cost 3 (t+1) (a-1)+penalty k*3^t≤3*((2*c+1)*3^t):=by
  rw [show 2*(k+1+t+1)+c=k+1+t+1+(k+c+(t+1)+1) by omega] at H
  obtain ⟨x,X,_,W⟩:=bill (k:=k) (t:=t+1) (b:=k+c) H G (blocks H.lip T A) R K
  have Q:=Reserve.upper (b:=k+c) (D:=t+1) H rfl X
  rw [←add_assoc (k+1) t 1,pow_succ' 3 (k+1+t),mul_left_comm (2*(k+1)) 3,
    show k+(t+1)=k+1+t by omega] at W
  rw [show 2*(k+c+1)+1=2*(k+1)+(2*c+1) by omega,add_mul] at Q
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide:0<3) (n:=k+1))
  rw [mul_add,mul_left_comm _ 3,mul_left_comm _ (penalty k),←pow_add,
    mul_left_comm (3^(k+1)) 3,mul_left_comm (3^(k+1)) (2*c+1),←pow_add]
  omega

theorem strong_max (H:Feasible 3 (k+1+t+1) (2*(k+1+t+1)+c) z)
    (T:Tint 3 (k+1+t+1) t z f)
    (G:Path (k+1) (t+1) (t+1) z f A)
    (K:3*((2*c+1)*3^t)<3*Torus.PrimeBudget.cost 3 (t+1) q+penalty k*3^t):
    groupSize 3 (k+1+t+1) f A≤3^(k+1)*q:=by
  obtain ⟨a,E⟩:=(blocks (k:=k+1) H.lip T A).multiple
  rw [←add_assoc (k+1) t 1] at E
  rw [E]
  apply Nat.mul_le_mul_left
  by_contra! R
  have P:=strong H T G E (by omega)
  have :=Torus.PrimeBudget.monotone (by decide:0<3) (t+1) (show q≤a-1 by omega)
  omega



end Torus.Pencil.Arbor.Depth.Trail
