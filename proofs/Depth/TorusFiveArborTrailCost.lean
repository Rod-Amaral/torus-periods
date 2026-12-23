import TorusFiveArborTrailWalk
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

theorem block_price (L:Lip 3 z) (G:Path k D t z f A) (B₁:Blocks k A t f)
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
    obtain ⟨x,X,C,P⟩:=pressure L (show Gain k D z f A from G) (E.symm ▸ H) b
    rw [E] at P
    refine ⟨x,X,C,?_⟩
    rw [V,Torus.PrimeBudget.cost,Nat.sub_self,mul_zero,mul_zero,zero_add,add_zero,←all_cost]
    exact Nat.mul_le_mul_left 3 P
  | succ t ih=>
    rw [←add_assoc k t 1] at R ⊢
    obtain ⟨i,I,M,Z₁⟩:=G.2
    obtain ⟨q,Q⟩:=(B₁ i).multiple
    rw [R,Q,mul_left_comm 3] at I
    rw [R,Q] at M
    have H:=Nat.pow_pos (by decide:0<3) (n:=k)
    have W:=Nat.le_of_mul_le_mul_left I H
    have Z:=scale_step K W (Nat.le_of_mul_le_mul_left M H) k t
    obtain ⟨x,X,C,P⟩:=ih (L.sub i) Z₁ (B₁ i) Q (by omega)
    have E:=late_charge L G.share (i:=i) X C b
    rw [R,Q] at E
    refine ⟨put i x,put_lt i X,C,?_⟩
    rw [pow_succ' 3 (k+t),mul_left_comm (2*k) 3]
    omega

theorem fee (L:Lip 3 z) (G:PartialPrefix 3 (m+1) D z f A)
    (X:x<3^m) (C:f (put i x)=A) (b:ℕ):
    groupSize 3 (m+1) f A+3*need m b D (child z i) x≤
      groupSize 3 m (f ∘ put i) A+need (m+1) b D z (put i x):=by
  have :=late_charge L G (i:=i) X C b
  have :=spare_step L i m b D x
  unfold need
  omega

theorem bill (H:Feasible 3 (k+1+t) (k+1+t+(b+D+1)) z)
    (G:Path (k+1) D t z f A) (B₁:Blocks (k+1) A t f)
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
    exact Reserve.start H G (B₁.solid (mem_range.mp X) C)
  | succ t ih=>
    rw [←add_assoc (k+1) t 1] at R H ⊢
    obtain ⟨i,I,M,Z₁⟩:=G.2
    obtain ⟨q,Q⟩:=(B₁ i).multiple
    rw [R,Q,mul_left_comm 3] at I
    rw [R,Q] at M
    have P:=Nat.pow_pos (by decide:0<3) (n:=k+1)
    have W:=Nat.le_of_mul_le_mul_left I P
    have Z:=scale_step K W (Nat.le_of_mul_le_mul_left M P) (k+1) t
    rw [show k+1+t+1+(b+D+1)=k+1+t+(b+D+1)+1 by omega] at H
    obtain ⟨x,X,C,V⟩:=ih (H.restrict i) Z₁ (B₁ i) Q (by omega)
    have E:=fee H.lip G.share (i:=i) X C b
    rw [R,Q] at E
    refine ⟨put i x,put_lt i X,C,?_⟩
    rw [pow_succ' 3 (k+1+t),mul_left_comm (2*(k+1)) 3,
      ←add_assoc k t 1,pow_succ' 3 (k+t),mul_left_comm (penalty k) 3]
    omega

end Torus.Pencil.Arbor.Depth.Trail
