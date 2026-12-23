import TorusFiveArborWordLine
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

omit [Fact p.Prime] in
theorem Rounded.less (W:Rounded p k a b c) (A:m≤a) (B:n≤b) (C:r≤c):Rounded p k m n r:=by
  obtain ⟨d,D,Q⟩:=W
  exact ⟨d,D,(Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.div_le_div_right (Nat.sub_le_sub_right A 1))
      (Nat.div_le_div_right (Nat.sub_le_sub_right B 1)))
      (Nat.div_le_div_right (Nat.sub_le_sub_right C 1))) 2).trans Q⟩

theorem Rounded.total (W:Rounded p k a b c):
    a+b+c≤p^k+Pivot.Majority.Rays.Fan.allowance p k:=by
  obtain ⟨d,D,Q⟩:=W
  cases k with
  | zero=>omega
  | succ k=>
    have H (x:ℕ):x≤((x-1)/p^d+1)*p^d:=by
      have P:0<p^d:=pow_pos (Fact.out:p.Prime).pos _
      have K:=(Nat.div_lt_iff_lt_mul P).mp (Nat.lt_succ_self ((x-1)/p^d))
      rw [Nat.succ_eq_add_one] at K
      omega
    have V:=Nat.mul_le_mul_right (p^d) (Nat.add_le_add_right Q 1)
    rw [add_mul (p^(k+1-d)),one_mul,←pow_add,Nat.sub_add_cancel D.le] at V
    have U:=Nat.pow_le_pow_right (Fact.out:p.Prime).pos (show d≤k by omega)
    rw [Pivot.Majority.Rays.Fan.allowance]
    nlinarith [H a,H b,H c]

theorem round_nine
    (Q:Rounded 3 2 a b c):a+b+c≤10 ∨
      (a≤3 ∧ b≤3) ∨ (a≤3 ∧ c≤3) ∨ (b≤3 ∧ c≤3):=by
  obtain ⟨d,J,U⟩:=Q
  interval_cases d <;>norm_num at U <;>omega

#print axioms Rounded.total
#print axioms round_nine

end Torus.Compression.Sums
