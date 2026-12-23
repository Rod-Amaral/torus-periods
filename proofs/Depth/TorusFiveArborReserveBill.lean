import TorusFiveArborReserveSpare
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

def penalty (k:ℕ):ℕ:=if k=0 then 3 else 5

theorem short (H:Feasible 3 (k+1) (k+1+(b+1)) z):
    Shortfall 3 k b (penalty k) z:=by
  cases k with
  | zero=>exact H.short1 (by decide)
  | succ k=>exact Trio.ternary_short H

theorem start (H:Feasible 3 (k+1) (k+1+(b+D+1)) z) (G:Gain (k+1) D z f A)
    (S:Solid 3 (k+1) f A):
    ∃x<3^(k+1),f x=A ∧ 2*(k+1)*3^(k+1)+penalty k*3^k≤3*need (k+1) b D z x:=by
  obtain ⟨x,X,W⟩:=short H
  rw [reserve H.lip G S] at W
  have K:=deep_full H.lip G S X b
  refine ⟨x,X,S _ X,?_⟩
  unfold need
  omega

theorem bill (H:Feasible 3 (k+1+t) (k+1+t+(b+D+1)) z)
    (G:Gain (k+1+t) D z f A) (B₁:Blocks (k+1) A t f)
    (R:groupSize 3 (k+1+t) f A=3^(k+1)*a) (K:0<a):
    ∃x<3^(k+1+t),f x=A ∧
      3*(3^(k+1)*Torus.PrimeBudget.cost 3 t (a-1))+2*(k+1)*3^(k+1+t)+penalty k*3^(k+t)
        ≤3*need (k+1+t) b D z x:=by
  induction t generalizing a z f with
  | zero=>
    have P:=Nat.pow_pos (by decide:0<3) (n:=k+1)
    have E:groupSize 3 (k+1) f A=3^(k+1):=B₁.resolve_left
      (ne_of_gt (show 0<groupSize 3 (k+1) f A by rw [add_zero] at R;rw [R];positivity))
    rw [add_zero,E] at R
    have V:a=1:=Nat.eq_of_mul_eq_mul_left P (by rw [mul_one,←R])
    obtain ⟨x,X⟩:=card_pos.mp (E.symm ▸ P:0<groupSize 3 (k+1) f A)
    obtain ⟨X,C⟩:=mem_filter.mp X
    rw [V,Torus.PrimeBudget.cost,Nat.sub_self,mul_zero,mul_zero,zero_add,add_zero,add_zero]
    exact start H G (B₁.solid (mem_range.mp X) C)
  | succ t ih=>
    rw [←add_assoc (k+1) t 1] at R H G ⊢
    obtain ⟨i,I,M⟩:=fullest (k+1+t) f A
    obtain ⟨q,Q⟩:=(B₁ i).multiple
    rw [R,Q,mul_left_comm 3] at I
    rw [R,Q] at M
    have P:=Nat.pow_pos (by decide:0<3) (n:=k+1)
    have W:=Nat.le_of_mul_le_mul_left I P
    have Z:=scale_step K W (Nat.le_of_mul_le_mul_left M P) (k+1) t
    rw [show k+1+t+1+(b+D+1)=k+1+t+(b+D+1)+1 by omega] at H
    obtain ⟨x,X,C,V⟩:=ih (H.restrict i) (G.down i) (B₁ i) Q (by omega)
    have E:=charge H.lip G (i:=i) X C b
    rw [R,Q] at E
    refine ⟨put i x,put_lt i X,C,?_⟩
    rw [pow_succ' 3 (k+1+t),mul_left_comm (2*(k+1)) 3,
      ←add_assoc k t 1,pow_succ' 3 (k+t),mul_left_comm (penalty k) 3]
    omega
end Torus.Pencil.Arbor.Depth.Reserve
