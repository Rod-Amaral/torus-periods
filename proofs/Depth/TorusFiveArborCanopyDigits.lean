import TorusFiveArborCanopyScale
namespace Torus.Pencil.Arbor.Depth.Canopy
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
open Torus.PrimeBudget

theorem compressed (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (J:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Gain (k+t+1) (t+1) z f A) (R:groupSize 3 (k+t+1) f A=3^k*a) (K:0<a):
    Torus.PrimeBudget.cost 3 (t+1) (a-1)≤(2*c+1)*3^t:=by
  obtain ⟨x,X,_,W⟩:=block_price (k:=k) (t:=t+1) H.lip G (blocks H.lip T A) R K (k+c-1)
  have Q:=late_limit (b:=k+c-1) (D:=t+1) H (by omega) X
  rw [←add_assoc k t 1,pow_succ' 3 (k+t),mul_left_comm (2*k) 3] at W
  rw [show 2*(k+c-1+1)+1=2*k+(2*c+1) by omega,add_mul] at Q
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide:0<3) (n:=k))
  rw [mul_left_comm _ (2*c+1),←pow_add]
  omega

theorem ceiling (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (J:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Gain (k+t+1) (t+1) z f A)
    (K:(2*c+1)*3^t<Torus.PrimeBudget.cost 3 (t+1) q):
    groupSize 3 (k+t+1) f A≤3^k*q:=by
  obtain ⟨a,E⟩:=(blocks H.lip T A).multiple
  rw [←add_assoc k t 1] at E
  rw [E]
  apply Nat.mul_le_mul_left
  by_contra! R
  have P:=compressed H J T G E (by omega)
  have :=Torus.PrimeBudget.monotone (by decide:0<3) (t+1) (show q≤a-1 by omega)
  omega

theorem scale729_2 (H:Feasible 3 6 14 z) (T:Tint 3 6 2 z f)
    (G:Gain 6 3 z f A):groupSize 3 6 f A≤567:=
  ceiling (k:=3) (t:=2) (c:=2) (q:=21) H (by decide) T G (by decide)

theorem scale729_3 (H:Feasible 3 6 14 z) (T:Tint 3 6 3 z f)
    (G:Gain 6 4 z f A):groupSize 3 6 f A≤486:=
  ceiling (k:=2) (t:=3) (c:=2) (q:=54) H (by decide) T G (by decide)

theorem scale729_4 (H:Feasible 3 6 14 z) (T:Tint 3 6 4 z f)
    (G:Gain 6 5 z f A):groupSize 3 6 f A≤366:=
  ceiling (k:=1) (t:=4) (c:=2) (q:=122) H (by decide) T G (by decide)
end Torus.Pencil.Arbor.Depth.Canopy
