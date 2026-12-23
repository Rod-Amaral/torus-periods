import TorusFiveSurgeSteps
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

theorem power_fact (n:ℕ) : n^n≤4^n*n.factorial:=by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  have w : n.factorial*n^n≤(n+n).factorial:=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) n)).trans Nat.factorial_mul_pow_le_factorial
  apply w.trans
  rw [←Nat.add_choose_mul_factorial_mul_factorial n n, mul_comm n.factorial (4^n*n.factorial)]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  simpa only [show 4=2^2 by decide, ←pow_mul,two_mul] using Nat.choose_le_two_pow (n+n) n

theorem upper_raw (pos:0<t) (le:N≤scaleTop (t+1)) (r:ℕ) :
    r^r*(rareSet N r).card≤(1024*t)^r*N:=by
  have s:4*rate (t+1)≤1024*t:=by unfold rate;omega
  calc
    _ ≤ (4^r*r.factorial)*(rareSet N r).card:=Nat.mul_le_mul_right _ (power_fact _)
    _ = 4^r*(r.factorial*(rareSet N r).card):=mul_assoc _ _ _
    _ ≤ 4^r*(rate (t+1)^r*N):=Nat.mul_le_mul_left _ (tail_upper le r)
    _ ≤ _:=by rw [←mul_assoc,←mul_pow];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s r)

end Torus.Distribution.Surge
