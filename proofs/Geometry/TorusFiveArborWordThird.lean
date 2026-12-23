import TorusFiveArborWordApply
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

/-- A uniform number of points that each group can have only if
three copies fit after rounding at some scale. -/
def oversize (p k t:ℕ):Prop:=
  ∀d<k,p^(k-d)≤3*((t-1)/p^d)+1

omit [Fact p.Prime] in
theorem oversize.excludes (H:oversize p k t) (X:t≤a) (Y:t≤b) (Z:t≤c):
    ¬Rounded p k a b c:=by
  intro V
  obtain ⟨d,D,U⟩:=V.less X Y Z
  have:=H d D
  omega

theorem thirds (k:ℕ):oversize 3 (k+1) (3^k+1):=by
  intro d D
  have T:3^k/3^d=3^(k-d):=by
    have V:3^k=3^d*3^(k-d):=by rw [←pow_add,Nat.add_sub_of_le (by omega)]
    conv_lhs=>rw [V]
    exact Nat.mul_div_cancel_left _ (by positivity)
  rw [Nat.add_sub_cancel,T,show k+1-d=k-d+1 by omega,pow_succ']
  omega

theorem thirdScale (P:p%3=1) (k:ℕ):oversize p k (p^k/3+1):=by
  intro d D
  have U:p^(k-d)%3=1:=by rw [Nat.pow_mod,P,one_pow];decide
  have T:p^k/p^d=p^(k-d):=by
    have V:p^k=p^d*p^(k-d):=by rw [←pow_add,Nat.add_sub_of_le D.le]
    conv_lhs=>rw [V]
    exact Nat.mul_div_cancel_left _ (pow_pos (Fact.out:p.Prime).pos _)
  rw [Nat.add_sub_cancel,Nat.div_div_eq_div_mul,mul_comm 3 (p^d),←Nat.div_div_eq_div_mul,T]
  omega

theorem raisedScale (P:p%3=2) (k:ℕ):oversize p (k+1) ((p+1)/3*p^k+1):=by
  intro d D
  have U:p≤3*((p+1)/3):=by omega
  have T:((p+1)/3*p^k)/p^d=(p+1)/3*p^(k-d):=by
    have V:(p+1)/3*p^k=(p+1)/3*p^(k-d)*p^d:=by
      rw [mul_assoc,←pow_add,Nat.sub_add_cancel (show d≤k by omega)]
    conv_lhs=>rw [V]
    exact Nat.mul_div_cancel _ (pow_pos (Fact.out:p.Prime).pos _)
  rw [Nat.add_sub_cancel,T,show k+1-d=k-d+1 by omega,pow_succ',←mul_assoc]
  exact (Nat.mul_le_mul_right _ U).trans (Nat.le_succ _)

#print axioms raisedScale
#print axioms thirds
#print axioms thirdScale

end Torus.Compression.Sums
