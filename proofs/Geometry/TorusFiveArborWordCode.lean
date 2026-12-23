import TorusFiveArborWord729
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

def code (p k d i:ℕ):ℕ:=i/p^d+i%p^d*p^(k-d)

theorem front (D:d≤k) {i:ℕ} (X:i<p^k):i/p^d<p^(k-d):=by
  rw [Nat.div_lt_iff_lt_mul (pow_pos (Fact.out:p.Prime).pos d),←pow_add,Nat.sub_add_cancel D]
  exact X

theorem code_lt (D:d≤k) {i:ℕ} (X:i<p^k):code p k d i<p^k:=by
  have B:=Nat.mul_le_mul_right (p^(k-d)) (Nat.mod_lt i (pow_pos (Fact.out:p.Prime).pos d))
  rw [Nat.succ_mul,←pow_add,Nat.add_sub_of_le D] at B
  exact lt_of_lt_of_le (by rw [code,add_comm];exact Nat.add_lt_add_left (front D X) _) B

theorem code_low (D:d≤k) {i:ℕ} (X:i<p^k):
    code p k d i%p^(k-d)=i/p^d:=by
  rw [code,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (front D X)]

theorem code_inj (D:d≤k) {i j:ℕ} (X:i<p^k) (Y:j<p^k)
    (Q:(code p k d i:ℤ)≡code p k d j [ZMOD (p:ℤ)^k]):i=j:=by
  rw [←Int.natCast_pow,Int.natCast_modEq_iff] at Q
  have T:=Q.eq_of_lt_of_lt (code_lt D X) (code_lt D Y)
  have L:i/p^d=j/p^d:=by rw [←code_low D X,T,code_low D Y]
  rw [code,code,L] at T
  have R:=Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out:p.Prime).pos _)
    (Nat.add_left_cancel T)
  exact (Nat.div_add_mod i (p^d)).symm.trans (by rw [L,R,Nat.div_add_mod])

omit [Fact p.Prime] in
theorem code_no (_D:d<k) (H:(a-1)/p^d+(b-1)/p^d+(c-1)/p^d+2≤p^(k-d))
    {i j l:ℕ} (X:i<a) (Y:j<b) (Z:l<c):
    ¬((code p k d i:ℤ)+code p k d j+code p k d l≡-1 [ZMOD (p:ℤ)^k]):=by
  intro L
  have V (t:ℕ):(code p k d t:ℤ)≡↑(t/p^d:ℕ) [ZMOD (p:ℤ)^(k-d)]:=by
    simp [code,Int.modEq_iff_dvd]
  have Q:=((V i).add (V j)).add (V l)
  have M:=Q.symm.trans (L.of_dvd (pow_dvd_pow _ (show k-d≤k by omega)))
  have F:((i/p^d+j/p^d+l/p^d+1:ℕ):ℤ)≡0 [ZMOD (p:ℤ)^(k-d)]:=by
    simp only [Nat.cast_add,Nat.cast_one]
    simpa only [neg_add_cancel] using M.add_right 1
  rw [←Int.natCast_pow,Int.modEq_zero_iff_dvd,Int.natCast_dvd_natCast] at F
  have T:=Nat.le_of_dvd (Nat.succ_pos _) F
  have U:=Nat.add_le_add (Nat.add_le_add
    (Nat.div_le_div_right (c:=p^d) (show i≤a-1 by omega))
    (Nat.div_le_div_right (c:=p^d) (show j≤b-1 by omega)))
    (Nat.div_le_div_right (c:=p^d) (show l≤c-1 by omega))
  omega

#print axioms code_no

end Torus.Compression.Sums
