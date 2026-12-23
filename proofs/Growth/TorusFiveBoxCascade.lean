import TorusFiveBoxPrime
import TorusFiveBoxProgress
namespace Torus.Refine
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}


theorem cascade (hm:0<m) (hb:0<b) (hd:0<d) (co:Nat.Coprime d m)
    (hj:6≤j) (cost:4^(j+1)≤b*d) (sieve:m≤2^(2^(2*j-3)))
    (stop:m≤4^((j-2)*2^n+3)) : Clear m b d n := by
  induction n generalizing j d with
  | zero =>
    rw [pow_zero,mul_one,show j-2+3=j+1 by omega] at stop
    exact done_box hm hb (stop.trans cost)
  | succ n ih =>
    obtain ⟨q,hq,lq,uq,pq⟩:=Distribution.fresh hj hm sieve
    have bill : 2*q≤b*d:=by
      rw [pow_succ] at cost
      omega
    apply progress hm hb hd co hq bill
    apply ih (j:=2*j-2) (by have := hq.pos; positivity) (co.mul_left pq) (by omega)
    · rw [show 2*j-2+1=j+1+(j-2) by omega,pow_add,←mul_assoc]
      exact Nat.mul_le_mul cost lq.le
    · exact sieve.trans (Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [pow_succ' 2 n,←mul_assoc,show (j-2)*2=2*j-2-2 by omega] at stop
    exact stop

theorem clear_range (hm:0<m) (hk:6≤k) (sieve:m≤2^(2^(2*k-3)))
    (stop:m≤4^((k-2)*2^n+3)) : Clear m 1 1 (n+k+2) :=
  repeated hm (cascade hm (by positivity) (by decide) (Nat.coprime_one_left m)
    hk (by rw [mul_one]) sieve stop)

#print axioms cascade
#print axioms clear_range
end Torus.Refine
