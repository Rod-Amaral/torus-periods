import TorusFiveDensityPairs
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem second (pr:∀ p∈S,p.Prime) (dv:∀ p∈S,p∣N) :
    N*(∑ m∈upto N,score S m^2)≤mass S N^2+N*mass S N := by
  have v (m:ℕ) : score S m^2 = ∑ p∈S,∑ q∈S,hit p m*hit q m := by
    rw [sq,show score S m=∑ p∈S,hit p m by rw [score,card_filter];rfl,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp_rw [v]
  rw [sum_comm,mul_sum]
  have z (p:ℕ) (hp:p∈S) :
      N*(∑ m∈upto N,∑ q∈S,hit p m*hit q m) ≤ N/p*mass S N + N*(N/p) := by
    rw [sum_comm,mul_sum]
    have w := sum_le_sum (s:=S) (fun q hq => pair_hits (pr p hp) (pr q hq) (dv p hp) (dv q hq))
    simpa only [sum_add_distrib,←mul_sum,sum_ite_eq,ite_eq_left hp,mass] using w
  have w := sum_le_sum z
  rw [sum_add_distrib,←sum_mul,←mul_sum,←mul_sum] at w
  rw [sq (mass S N),←mul_sum]
  exact w

theorem pointwise (m:ℕ) (high:4*r*N≤mass S N) :
    (if score S m<r then mass S N^2 else 0)+4*mass S N*N*score S m ≤
      2*N^2*score S m^2+2*mass S N^2 := by
  split
  next v =>
    have g := Nat.mul_le_mul_right (mass S N)
      ((Nat.mul_le_mul_right N (Nat.mul_le_mul_left 4 v.le)).trans high)
    nlinarith only [g,Nat.zero_le (N^2*score S m^2)]
  · have g : 2*(N*score S m)*mass S N ≤ (N*score S m)^2+mass S N^2 := by
      exact_mod_cast (show 2*((N:ℤ)*(score S m:ℤ))*mass S N ≤
        ((N:ℤ)*(score S m:ℤ))^2+(mass S N:ℤ)^2 from by
          nlinarith only [sq_nonneg ((N:ℤ)*score S m-mass S N)])
    nlinarith only [g]

theorem variance_bound (pr:∀ p∈S,p.Prime) (dv:∀ p∈S,p∣N)
    (high:4*r*N≤mass S N) (pos:0<mass S N) :
    ((upto N).filter (fun m => score S m<r)).card*mass S N≤2*N^2 := by
  have g := sum_le_sum (s:=upto N) (fun m _ => pointwise m high)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,←mul_sum,
    total,←mul_sum,sum_const,smul_eq_mul,size_upto] at g
  have v := Nat.mul_le_mul_left (2*N) (second pr dv)
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith only [v,g]

#print axioms second
#print axioms variance_bound
end Torus.Distribution
