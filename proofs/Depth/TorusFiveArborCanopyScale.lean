import TorusFiveArborCanopyBlocks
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

theorem scale_step (K:0<a) (V:a≤3*q) (W:q≤a) (k t:ℕ):
    3^k*Torus.PrimeBudget.cost 3 (t+1) (a-1)+3^k*q≤
      3^k*a+3*(3^k*Torus.PrimeBudget.cost 3 t (q-1)):=by
  have E:=Nat.mul_le_mul_left (3^k) (Torus.PrimeBudget.step (by decide:0<3) t K V W)
  rw [mul_add,Nat.mul_sub,mul_left_comm _ 3] at E
  have :=Nat.mul_le_mul_left (3^k) W
  omega

theorem block_price (L:Lip 3 z) (G:Gain (k+t) D z f A) (B₁:Blocks k A t f)
    (R:groupSize 3 (k+t) f A=3^k*a) (K:0<a) (b:ℕ):
    ∃x<3^(k+t),f x=A ∧ 3*(3^k*Torus.PrimeBudget.cost 3 t (a-1))+2*k*3^(k+t)
      ≤3*Duet.late (k+t) b D z x:=by
  induction t generalizing a z f with
  | zero=>
    have H:=Nat.pow_pos (by decide:0<3) (n:=k)
    have E:groupSize 3 k f A=3^k:=B₁.resolve_left
      (ne_of_gt (show 0<groupSize 3 k f A by rw [add_zero] at R;rw [R];positivity))
    rw [add_zero,E] at R
    have V:a=1:=Nat.eq_of_mul_eq_mul_left H (by rw [mul_one,←R])
    obtain ⟨x,X,C,P⟩:=pressure L G (E.symm ▸ H) b
    rw [add_zero,E] at P
    refine ⟨x,X,C,?_⟩
    rw [V,Torus.PrimeBudget.cost,Nat.sub_self,mul_zero,mul_zero,zero_add,add_zero,←all_cost]
    exact Nat.mul_le_mul_left 3 P
  | succ t ih=>
    rw [←add_assoc k t 1] at R G ⊢
    obtain ⟨i,I,M⟩:=fullest (k+t) f A
    obtain ⟨q,Q⟩:=(B₁ i).multiple
    rw [R,Q,mul_left_comm 3] at I
    rw [R,Q] at M
    have H:=Nat.pow_pos (by decide:0<3) (n:=k)
    have W:=Nat.le_of_mul_le_mul_left I H
    have Z:=scale_step K W (Nat.le_of_mul_le_mul_left M H) k t
    obtain ⟨x,X,C,P⟩:=ih (L.sub i) (G.down i) (B₁ i) Q (by omega)
    have E:=late_charge L G.share (i:=i) X C b
    rw [R,Q] at E
    refine ⟨put i x,put_lt i X,C,?_⟩
    rw [pow_succ' 3 (k+t),mul_left_comm (2*k) 3]
    omega
end Torus.Pencil.Arbor.Depth.Canopy
