import TorusFiveArborOffsetRotated
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

omit [Fact p.Prime] in
theorem advance (p k d h i:ℕ):
    code p k (min (h+d) k) i*p^h≡(i/p^(h+d))*p^(min h (k-d)) [MOD p^(k-d)]:=by
  by_cases L:h+d≤k
  · rw [min_eq_left L,min_eq_left (show h≤k-d by omega),code,Nat.add_mul,mul_assoc,
        ←pow_add,show k-(h+d)+h=k-d by omega]
    rw [Nat.ModEq,Nat.add_mul_mod_self_right]
  rw [min_eq_right (show k-d≤h by omega)]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
    (pow_dvd_pow p (show k-d≤h by omega)) _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm

def top (p k d h:ℕ):ℕ:=p^min h (k-d)
def bottom (p k d h:ℕ):ℕ:=p^(k-d-min h (k-d))

omit [Fact p.Prime] in
theorem product (p k d h:ℕ):top p k d h*bottom p k d h=p^(k-d):=by
  rw [top,bottom,←pow_add,Nat.add_sub_of_le (min_le_right _ _)]

theorem avoid (D:d<k) (H:(a-1)/p^(h+d)+(b-1)/p^d+(c-1)/p^d+2≤p^(k-d))
    {i j l:ℕ} (X:i<a) (Y:j<b) (Z:l<c) (B:b≤p^k) (C:c≤p^k):
    ¬((rotated p k d (top p k d h) (bottom p k d h) true l:ℤ)≡
      (rotated p k d (top p k d h) (bottom p k d h) false j:ℤ)+
      (code p k (min (h+d) k) i:ℤ)*(p:ℤ)^h [ZMOD (p:ℤ)^k]):=by
  intro L
  rw [←Int.natCast_pow,←Int.natCast_pow,←Nat.cast_mul,←Nat.cast_add,
    Int.natCast_modEq_iff] at L
  have P:=product p k d h
  have U:0<bottom p k d h:=pow_pos (Fact.out:p.Prime).pos _
  have V:0<top p k d h:=pow_pos (Fact.out:p.Prime).pos _
  have R:=L.of_dvd (pow_dvd_pow p (show k-d≤k by omega))
  have clear (rev:Bool) (x:ℕ):rotated p k d (top p k d h) (bottom p k d h) rev x≡
      turn (top p k d h) (bottom p k d h) (indexAt rev (top p k d h*bottom p k d h) (x/p^d))
      [MOD p^(k-d)]:=by rw [rotated,Nat.ModEq,Nat.add_mul_mod_self_right]
  have W:=(clear true l).symm.trans (R.trans ((clear false j).add (advance p k d h i)))
  rw [←P] at W
  have T:=turn_step V U (index_lt (rev:=false) D.le P (Y.trans_le B))
    (index_lt (rev:=true) D.le P (Z.trans_le C)) W
  simp only [indexAt,Bool.false_eq_true,ite_false,ite_true,P] at T
  have F:=Nat.add_le_add (Nat.add_le_add
    (Nat.div_le_div_right (c:=p^(h+d)) (show i≤a-1 by omega))
    (Nat.div_le_div_right (c:=p^d) (show j≤b-1 by omega)))
    (Nat.div_le_div_right (c:=p^d) (show l≤c-1 by omega))
  omega

#print axioms avoid

end Torus.Compression.Sums
