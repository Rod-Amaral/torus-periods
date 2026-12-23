import TorusFivePackArea
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}

variable {u v q X Y Z:ℤ}

def component (p r:ℕ) (u X:ℤ) : Point := (r,u+(p:ℤ)*X)

theorem take_digit (L:Flat (↑p) ((p:ℤ)^(n+1)) (component p r u X) (component p s v Y)
    (component p w q Z)) : (p:ℤ)∣area r s w u v q := by
  obtain ⟨A,B,C,D,hA,hB,hC,hD,e⟩ := L
  have dv := dvd_pow_self (p:ℤ) (Nat.succ_ne_zero n)
  have by' : B ≡ v-u [ZMOD p] := (hB.of_dvd dv).trans (low.sub low)
  have dz : D ≡ q-u [ZMOD p] := (hD.of_dvd dv).trans (low.sub low)
  have z := (hA.mul dz).sub (by'.mul hC)
  rw [e,sub_self] at z
  exact Int.modEq_zero_iff_dvd.mp z.symm

theorem strip_digit (hp:0<p) (L:Flat (↑p) ((p:ℤ)^(n+1)) (component p r u X)
    (component p s v Y) (component p w q Z)) (ev:u=v) (eq:u=q) :
    Flat (↑p) ((p:ℤ)^n) (r,X) (s,Y) (w,Z) := by
  rw [pow_succ'] at L
  conv at L => arg 1;rw [←one_mul (p:ℤ)]
  apply shrink one_ne_zero (show (p:ℤ)≠0 by positivity) L
  all_goals simp [component,←ev,←eq,mul_sub]

def span (h:ℕ) := max 1 (h/2)

theorem piece_bound (h:ℕ) (U:ℤ) :
    0≤piece h (span h) U ∧ piece h (span h) U ≤ (2:ℤ)^(h/2) := by
  have lo : 0≤piece h (span h) U := Int.emod_nonneg _ (by positivity)
  have hi : piece h (span h) U < (2:ℤ)^(span h) := Int.emod_lt_of_pos _ (by positivity)
  refine ⟨lo,?_⟩
  unfold span at *
  by_cases e:h/2=0
  · rw [e] at hi ⊢
    norm_num at hi ⊢
    omega
  rw [max_eq_right (by omega : 1≤h/2)] at hi ⊢
  exact hi.le

variable {i m o:Group a p}
abbrev atBit (t h:ℕ) (i:Group a p) := piece h (span h) (Cell a t i)

theorem integer_test (odd:Nat.Coprime 2 p) (big:p≤2^t)
    (g:Agree h (Cell a t i) (Cell a t m) (Cell a t o))
    (d:(p:ℤ)∣area (col i) (col m) (col o) (atBit t h i) (atBit t h m) (atBit t h o)) :
    Straight t h (span h) i m o := by
  have z := (unpack_bits i.2.1.isLt m.2.1.isLt (i.2.2.isLt.trans_le big)
    (m.2.2.isLt.trans_le big) g.1).2
  have w := (unpack_bits i.2.1.isLt o.2.1.isLt (i.2.2.isLt.trans_le big)
    (o.2.2.isLt.trans_le big) g.2).2
  have c (u:Group a p) : 0≤atBit t h u ∧ atBit t h u≤(2:ℤ)^(h/2) := piece_bound _ _
  exact sub_eq_zero.mp (area_zero odd i.2.2.isLt m.2.2.isLt o.2.2.isLt
    (c i).1 (c m).1 (c o).1 (c i).2 (c m).2 (c o).2 z w d)

#print axioms integer_test
end Torus.Interleave
