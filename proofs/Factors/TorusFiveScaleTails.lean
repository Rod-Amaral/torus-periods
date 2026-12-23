import TorusFiveScaleVariance
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem lower_tail (pr:∀ p∈S,p.Prime) (sub:S⊆upto N)
    (high:4*r*N≤mass S N) (pos:0<mass S N) :
    ((upto N).filter (fun m => score S m<r)).card*mass S N≤8*N^2 := by
  have g := sum_le_sum (s:=upto N) (fun m _ => pointwise m high)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,←mul_sum,
    total,←mul_sum,sum_const,smul_eq_mul,size_upto] at g
  have v := Nat.mul_le_mul_left (2*N) (second_all pr sub)
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith only [v,g]

theorem upper_point (m:ℕ) (low:mass S N≤r*N) :
    (if 2*r≤score S m then (r*N)^2 else 0)+2*mass S N*N*score S m ≤
      N^2*score S m^2+mass S N^2 := by
  split
  next v =>
    have g : mass S N+r*N ≤ N*score S m := by
      have := Nat.mul_le_mul_right N v
      rw [mul_assoc,mul_comm (score S m)] at this
      omega
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le g
    rw [mul_assoc _ N,←mul_pow,e]
    nlinarith only [Nat.zero_le (r*N*d),Nat.zero_le (d^2)]
  · have g : 2*(N*score S m)*mass S N ≤ (N*score S m)^2+mass S N^2 := by
      exact_mod_cast (show 2*((N:ℤ)*(score S m:ℤ))*mass S N ≤
        ((N:ℤ)*(score S m:ℤ))^2+(mass S N:ℤ)^2 from by
          nlinarith only [sq_nonneg ((N:ℤ)*score S m-mass S N)])
    nlinarith only [g]

theorem upper_tail (pr:∀ p∈S,p.Prime) (sub:S⊆upto N)
    (low:mass S N≤r*N) (pn:0<N) (pos:0<r) :
    r*((upto N).filter (fun m => 2*r≤score S m)).card ≤ 4*N := by
  have g := sum_le_sum (s:=upto N) (fun m _ => upper_point m low)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,←mul_sum,
    total,←mul_sum,sum_const,smul_eq_mul,size_upto] at g
  have v := Nat.mul_le_mul_left N (second_all pr sub)
  have w := Nat.mul_le_mul_left (4*N^2) low
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos (Nat.pow_pos pn (n:=2)))
  nlinarith only [v,g,w]

#print axioms lower_tail
#print axioms upper_tail
end Torus.Distribution
