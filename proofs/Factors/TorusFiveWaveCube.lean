import TorusFiveWaveRows
namespace Torus.Bridge
open Finset

theorem ag_cube {x y z:ℕ} (h : z^3<x^2*y) : 3*z<2*x+y := by
  by_contra! no
  have cmp : 27*(x^2*y)≤(2*x+y)^3 := by
    zify
    nlinarith [mul_nonneg (sq_nonneg ((x:ℤ)-y)) (show (0:ℤ)≤ 8*x+y by positivity)]
  have up := Nat.pow_le_pow_left no 3
  nlinarith only [cmp,up,h]

theorem cubic_total {I:Type} [Fintype I] (w a b:I→ℕ) (C:ℕ)
    (le:∀ i, C*(w i)^3≤(a i)^2*b i) :
    C*(∑ i, w i)^3 ≤ (∑ i, a i)^2*(∑ i, b i) := by
  let W := ∑ i,w i
  let A := ∑ i,a i
  let B := ∑ i,b i
  by_contra! bad
  change A^2*B<C*W^3 at bad
  have pos := Nat.pos_of_ne_zero (show C≠0 by intro e;rw [e,zero_mul] at bad;omega)
  have ex : ∃ i, 0<w i := by
    by_contra! no
    have e : W=0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (no i)
    simp [e] at bad
  obtain ⟨i,hi⟩ := ex
  have tr : 0<(a i)^2*b i := lt_of_lt_of_le (by positivity) (le i)
  have ia : 0<a i := by
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z] at tr
  have ib : 0<b i := by
    by_contra! z
    simp [Nat.eq_zero_of_le_zero z] at tr
  have ap : 0<A := ia.trans_le (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have bp : 0<B := ib.trans_le (single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have local_lt (j:I) (hj:0<w j) :
      3*(A*B*w j)<2*(W*B*a j)+W*A*b j := by
    apply ag_cube
    calc
      _ = (A^2*B)*(A*B^2*(w j)^3) := by ring
      _ < (C*W^3)*(A*B^2*(w j)^3) := Nat.mul_lt_mul_of_pos_right bad (by positivity)
      _ = W^3*A*B^2*(C*(w j)^3) := by ring
      _ ≤ W^3*A*B^2*((a j)^2*b j) := Nat.mul_le_mul_left _ (le j)
      _ = _ := by ring
  have lo (j:I) (_ : j∈univ) : 3*(A*B*w j)≤2*(W*B*a j)+W*A*b j := by
    rcases Nat.eq_zero_or_pos (w j) with e|e
    · simp [e]
    exact (local_lt j e).le
  have huge := sum_lt_sum lo ⟨i,mem_univ _,local_lt i hi⟩
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum,←mul_sum] at huge
  change 3*(A*B*W)<2*(W*B*A)+W*A*B at huge
  nlinarith only [huge]

#print axioms cubic_total
end Torus.Bridge
