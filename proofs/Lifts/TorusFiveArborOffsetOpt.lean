import TorusFiveArborOffsetRound
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

namespace Scale
variable {u v w:ℕ}

def best (p h k:ℕ):ℕ:=min k ((p-1).factorization 2*h+1)
def maximum (p h k:ℕ):ℕ:=size p h k (best p h k)

omit [Fact p.Prime] in
theorem advance (L:r≤u) (U:u≤k) (B:(p^h*p^r)%base (p^h)≤p^h):
    size p h k r≤size p h k u:=by
  have V:=Nat.mul_le_mul_right (p^(k-u)) (up B (p^(u-r)))
  rw [mul_assoc,←pow_add,←pow_add,show u-r+(k-u)=k-r by omega,Nat.add_sub_of_le L] at V
  exact V

omit [Fact p.Prime] in
theorem back (L:r≤u) (U:u≤k) (B:p^h<(p^h*p^r)%base (p^h)):
    size p h k u≤size p h k r:=by
  have V:=Nat.mul_le_mul_right (p^(k-u)) (down B (p^(u-r)))
  rw [mul_assoc _ (p^(u-r)),←pow_add,←pow_add,show u-r+(k-u)=k-r by omega,Nat.add_sub_of_le L] at V
  exact V

theorem optimize (H:0<h) (U:r≤k):size p h k r≤maximum p h k:=by
  have D:2^((p-1).factorization 2)∣p-1:=Nat.ordProj_dvd (p-1) 2
  have N:¬2^((p-1).factorization 2+1)∣p-1:=
    Nat.pow_succ_factorization_not_dvd (by have:=(Fact.out:p.Prime).two_le;omega) Nat.prime_two
  unfold maximum best
  rcases lt_or_ge r ((p-1).factorization 2*h+1) with L|L
  · exact advance (le_min U L.le) (min_le_left _ _) (before H D (by omega))
  rw [min_eq_right (L.trans U)]
  exact back L U (turn_up H D N)

#print axioms optimize

end Scale

end Torus.Compression.Sums
