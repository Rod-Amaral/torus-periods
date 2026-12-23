import TorusFiveArborWordQuota
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

theorem room.witness (R:room p k a b c):
    ∃x y z:Word p k,number x≤a ∧ number y≤b ∧ number z≤c ∧ x+y+z=last p k:=by
  induction k generalizing a b c with
  | zero=>exact ⟨0,0,0,by simp [number],by simp [number],by simp [number],
      funext fun i=>Fin.elim0 i⟩
  | succ k ih=>
    obtain ⟨i,j,l,I,J,L,U,X,Y,Z⟩:=upperDigit R
    obtain ⟨x,y,z,H,T,V,W⟩:=ih (R.tail U X Y Z)
    refine ⟨_,_,_,expand H X I,expand T Y J,expand V Z L,appendSum W ?_⟩
    have D:=congrArg (fun n:ℕ=>(n:ZMod p)) U
    push_cast at D
    rw [ZMod.natCast_self] at D
    exact eq_neg_of_add_eq_zero_left D

theorem heads (x:Word p (k+1)) (D:d≤k):
    number x/p^d=number (fun j:Fin k=>x j.succ)/p^d+(x 0).val*p^(k-d):=by
  have P:0<p^d:=pow_pos (Fact.out:p.Prime).pos _
  rw [number,add_comm]
  conv_lhs=>lhs;rhs;rw [show (x 0).val*p^k=(x 0).val*p^(k-d)*p^d by
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel D]]
  rw [Nat.add_mul_div_right _ _ P]

theorem necessary (L:x+y+z=last p k):room p k (number x) (number y) (number z):=by
  induction k with
  | zero=>intro d _;simp
  | succ k ih=>
    intro d D
    by_cases Q:d≤k
    · have R:=(ih (x:=fun j=>x j.succ) (y:=fun j=>y j.succ) (z:=fun j=>z j.succ)
        (funext fun j=>congrFun L j.succ)) d Q
      have U:x 0+y 0+z 0= -1:=congrFun L 0
      have T:=Nat.mul_le_mul_right (p^(k-d)) (floor U)
      rw [heads x Q,heads y Q,heads z Q,show k+1-d=k-d+1 by omega,pow_succ']
      nlinarith
    rw [show k+1-d=0 by omega,pow_zero]
    exact Nat.le_add_left _ _

#print axioms room.witness
#print axioms necessary

end Torus.Compression.Sums
