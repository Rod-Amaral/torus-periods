import TorusFiveArborOffsetTurn
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

def indexAt (rev:Bool) (q u:ℕ):ℕ:=if rev then q-1-u else u

def rotated (p k d m n:ℕ) (rev:Bool) (i:ℕ):ℕ:=
  turn m n (indexAt rev (m*n) (i/p^d))+i%p^d*p^(k-d)

variable {rev:Bool}

theorem index_lt (D:d≤k) (L:m*n=p^(k-d)) (X:a<p^k):
    indexAt rev (m*n) (a/p^d)<m*n:=by
  rw [L]
  have:=front D X
  have:=Nat.zero_le (a/p^d)
  unfold indexAt
  split <;>omega

theorem rotated_lt (D:d≤k) (U:0<n) (L:m*n=p^(k-d)) (X:a<p^k):
    rotated p k d m n rev a<p^k:=by
  have B:=Nat.mul_le_mul_right (p^(k-d)) (Nat.mod_lt a (pow_pos (Fact.out:p.Prime).pos d))
  rw [Nat.succ_mul,←pow_add,Nat.add_sub_of_le D] at B
  have R:=turn_lt U (index_lt (rev:=rev) D L X)
  rw [L] at R
  apply lt_of_lt_of_le _ B
  rw [rotated,add_comm]
  exact Nat.add_lt_add_left (by rw [L];exact R) _

theorem rotated_low (D:d≤k) (U:0<n) (L:m*n=p^(k-d)) (X:a<p^k):
    rotated p k d m n rev a%p^(k-d)=turn m n (indexAt rev (m*n) (a/p^d)):=by
  rw [rotated,Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt ((turn_lt U (index_lt D L X)).trans_eq L)

theorem rotated_inj (D:d≤k) (V:0<m) (U:0<n) (L:m*n=p^(k-d)) (X:a<p^k) (Y:b<p^k)
    (Q:(rotated p k d m n rev a:ℤ)≡rotated p k d m n rev b [ZMOD (p:ℤ)^k]):a=b:=by
  rw [←Int.natCast_pow,Int.natCast_modEq_iff] at Q
  have T:=Q.eq_of_lt_of_lt (rotated_lt D U L X) (rotated_lt D U L Y)
  have J:=congrArg (·%p^(k-d)) T
  rw [rotated_low D U L X,rotated_low D U L Y] at J
  have R:=turn_inj V U (index_lt D L Y) (index_lt D L X) J
  have C:a/p^d=b/p^d:=by
    rw [L] at R
    have:=front D X
    have:=front D Y
    unfold indexAt at R
    split at R <;>omega
  rw [rotated,rotated,J] at T
  have H:=Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out:p.Prime).pos _)
    (Nat.add_left_cancel T)
  exact (Nat.div_add_mod a (p^d)).symm.trans (by rw [C,H,Nat.div_add_mod])

#print axioms rotated_inj

end Torus.Compression.Sums
