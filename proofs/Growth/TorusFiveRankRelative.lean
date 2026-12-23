import TorusFiveRankBracket
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

theorem power_le (p k:ℕ) : (p+1-k)*(p+1)^k ≤ (p+1)*p^k:=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ p]
    have w:(p+1-(k+1))*(p+1) ≤ (p+1-k)*p:=by
      rcases le_total (k+1) (p+1) with a|a
      · have eq:p+1-k=p+1-(k+1)+1:=by omega
        rw [eq,add_mul,mul_add]
        omega
      rw [Nat.sub_eq_zero_of_le a,zero_mul]
      exact Nat.zero_le _
    calc
      _ = (p+1)^k*((p+1-(k+1))*(p+1)):=by ring
      _ ≤ (p+1)^k*((p+1-k)*p):=Nat.mul_le_mul_left _ w
      _ = (p+1-k)*(p+1)^k*p:=by ring
      _ ≤ _:=by rw [←mul_assoc (p+1) (p^k)];exact Nat.mul_le_mul_right p ih

theorem power_two (lim:2*k≤p+1) : (p+1)^k≤2*p^k:=by
  apply Nat.le_of_mul_le_mul_left _ (by omega:0<p+1)
  calc
    _ ≤ 2*(p+1-k)*(p+1)^k:=Nat.mul_le_mul_right _ (by omega)
    _ = 2*((p+1-k)*(p+1)^k):=by ring
    _ ≤ 2*((p+1)*p^k):=Nat.mul_le_mul_left _ (power_le _ _)
    _ = _:=by ring

theorem relative (h:apart s S) (eq:m=∏q∈S,q) (sz:S.card=k)
    (hp:p.Prime) (large:12*m+4≤p) :
    (m*p)^(k+2) ≤ m^(k+1)*exactFormula (m*p) ∧ m*exactFormula (m*p) ≤ 2*(m*p)^(k+2):=by
  obtain ⟨l,r⟩:=bracket h eq hp large
  have small:k≤m:=by
    have d:2^S.card ≤∏q∈S,q:=by
      rw [←prod_const]
      exact prod_le_prod fun _ hq=>(h.1 _ hq).1.two_le
    exact Nat.lt_two_pow_self.le.trans (by rwa [←sz,eq])
  rw [sz] at l r
  constructor
  · calc
      _ = m^(k+1)*(p^2*(m*p^k)):=by rw [mul_pow,pow_add,pow_add,pow_succ];ring
      _ ≤ _:=Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ p) k))).trans l)
  have w:=power_two (by omega:2*k≤p+1)
  apply (Nat.mul_le_mul_left m r).trans
  rw [mul_pow]
  exact (Nat.mul_le_mul_left m (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ w)))).trans_eq (by rw [mul_pow,pow_add,pow_add];ring)

#print axioms relative

end Torus.Distribution.Rank
