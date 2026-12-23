import TorusFiveArborOffset729
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

def turn (m n j:ℕ):ℕ:=j/n+j%n*m

theorem turn_small (U:0<n) (X:a<m*n):a/n<m:=(Nat.div_lt_iff_lt_mul U).mpr X

theorem turn_low (U:0<n) (X:a<m*n):turn m n a%m=a/n:=by
  rw [turn,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (turn_small U X)]

theorem turn_lt (U:0<n) (X:a<m*n):turn m n a<m*n:=by
  have B:=Nat.mul_le_mul_right m (Nat.mod_lt a U)
  rw [Nat.succ_mul,mul_comm n m] at B
  exact lt_of_lt_of_le (by rw [turn,add_comm];exact Nat.add_lt_add_left (turn_small U X) _) B

theorem turn_step (V:0<m) (U:0<n) (X:a<m*n) (Y:b<m*n)
    (Q:turn m n b≡turn m n a+t*m [MOD m*n]):b≤a+t:=by
  have L:=Q.of_dvd (dvd_mul_right m n)
  rw [Nat.ModEq,Nat.add_mul_mod_self_right,turn_low U Y,turn_low U X] at L
  have B:turn m n b≤turn m n a+t*m:=by
    rw [←Nat.mod_eq_of_lt (turn_lt U Y),Q]
    exact Nat.mod_le _ _
  rw [turn,turn,L,add_assoc,←Nat.add_mul] at B
  have T:=Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left B) V
  have J:=Nat.div_add_mod b n
  rw [L] at J
  have H:=Nat.div_add_mod a n
  omega

theorem turn_inj (V:0<m) (U:0<n) (X:a<m*n) (Y:b<m*n)
    (Q:turn m n b=turn m n a):b=a:=by
  exact le_antisymm (turn_step (t:=0) V U X Y (by rw [Q,zero_mul,add_zero]))
    (turn_step (t:=0) V U Y X (by rw [Q,zero_mul,add_zero]))

#print axioms turn_step

end Torus.Compression.Sums
