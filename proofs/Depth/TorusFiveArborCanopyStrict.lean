import TorusFiveArborCanopyPriority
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

theorem strict (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (J:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Gain (k+t+1) (t+1) z f A):
    (2*t+3)*groupSize 3 (k+t+1) f A<(2*c+2)*3^(k+t+1):=by
  by_cases K:0<groupSize 3 (k+t+1) f A
  case neg=>
    rw [show groupSize 3 (k+t+1) f A=0 by omega,mul_zero]
    positivity
  obtain ⟨x,X⟩:=card_pos.mp K
  obtain ⟨X,C⟩:=mem_filter.mp X
  obtain ⟨u,U,E,Q⟩:=Transversal.late_strict (b:=k+c-1) (D:=t+1) H (by omega)
    (mem_range.mp X)
  have V:f u=A:=((T.diff (mem_range.mp X) U).mpr E).symm.trans C
  obtain ⟨y,Y,_,R,Z⟩:=priority (k:=k) (t:=t+1) H.lip G (blocks H.lip T A) U V (k+c-1)
  rw [←add_assoc k t 1,show 2*(t+1)+1=2*t+3 by omega] at R Z
  have B₁:=late_limit (b:=k+c-1) (D:=t+1) H (by omega) Y
  rw [show 2*(k+c-1+1)+1=2*k+(2*c+1) by omega,add_mul,add_mul _ 1,one_mul] at B₁ Q
  rw [pow_succ' 3 (k+t),mul_left_comm (2*k) 3] at R Z
  rw [pow_succ' 3 (k+t),mul_left_comm (2*c+2) 3,add_mul (2*c) 2]
  by_contra! L
  have W:=Z (by omega)
  subst y
  omega

theorem majority (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (J:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Gain (k+t+1) (t+1) z f A)
    (N:3^(k+t+1)≤2*groupSize 3 (k+t+1) f A):
    t≤2*c:=by
  have S:=strict H J T G
  by_contra! L
  have P:=Nat.mul_le_mul_right (groupSize 3 (k+t+1) f A)
    (show (2*c+2)*2≤2*t+3 by omega)
  rw [mul_assoc] at P
  exact S.not_ge ((Nat.mul_le_mul_left _ N).trans P)

theorem strict729_3 (H:Feasible 3 6 14 z) (T:Tint 3 6 3 z f)
    (G:Gain 6 4 z f A):groupSize 3 6 f A≤477:=by
  have S:=strict (k:=2) (t:=3) (c:=2) H (by decide) T G
  have E:9∣groupSize 3 6 f A:=(blocks (k:=2) (t:=3) H.lip T A).multiple
  norm_num at S
  omega
end Torus.Pencil.Arbor.Depth.Canopy
