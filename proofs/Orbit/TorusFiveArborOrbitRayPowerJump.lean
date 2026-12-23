import TorusFiveArborOrbitRayMinimum
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

theorem separated_pair (Q:q.Prime) (big:17≤q) (W:separation q p d):
    Separated (2*q) p d:=by
  refine ⟨W.1,fun r h V=>?_⟩
  have B:2<q:=by omega
  have C:=(Nat.coprime_primes Nat.prime_two Q).mpr B.ne
  rcases h.dvd_mul.mp V with G|G
  · have :=(Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp G
    subst r
    rw [Nat.factorization_mul (by decide) Q.ne_zero,add_apply,Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp C),pow_one]
    exact ⟨W.1,Or.inl (by have :=W.1;omega)⟩
  have :=(Nat.prime_dvd_prime_iff_eq h Q).mp G
  subst r
  rw [Nat.factorization_mul (by decide) Q.ne_zero,add_apply,Q.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (Q.coprime_iff_not_dvd.mp C.symm),zero_add,pow_one]
  exact W

def missed (q p b:ℕ):=2*q*(p+1-q^b)
def failAt (q p a b:ℕ):Prop:=2^a<p+1-missed q p b+
  (q-1)*meetFloor q b (p+1-missed q p b)

theorem power_jump (P:p.Prime) (Q:q.Prime) (big:17≤q) (large:12*q+4≤p)
    (low:0<b) (hi:q^b<p+1) (W:separation q p (missed q p b)) (Z:failAt q p a b)
    (H:IsPeriod (2*q*p) l):a<l.factorization 2:=by
  by_contra! h
  have B:=minimum_paint P Q (by omega) (by omega) low hi.le
  have C:=small_binary P Q (by omega) (by omega) H h b
  have E:2*q*(p+1)≤tau (2*q*p) (2^a*q^(b+1)*p)+missed q p b:=by
    have :=Nat.mul_le_mul_left 2 B
    have J:=Nat.mul_le_mul_left (2*q) hi.le
    simp only [mul_assoc] at J
    rw [C]
    unfold missed
    simp only [Nat.mul_sub,mul_assoc 2 q]
    omega
  have U:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have V:Nat.Coprime q p:=(Nat.coprime_primes Q P).mpr (by omega)
  have T:=((U.mul_left V).mul_left ((U.pow_left a).mul_left (V.pow_left (b+1))))
  let _ : Fact q.Prime:=⟨Q⟩
  have L:=primary_labels P (Nat.mul_pos (Nat.pow_pos Nat.prime_two.pos) (Nat.pow_pos Q.pos))
    (separated_pair Q big W) (T.mul_right T) E
  unfold failAt at Z
  exact Z.not_ge (labels big (by have :=W.1;omega) L)

end Torus.Duplex.Ridge.Palette
