import TorusFiveBlockCases
import TorusFiveBinaryExactTwo

namespace Torus.Block
variable {q a p t : ℕ}

theorem options (hq : q.Prime) (ha : 0<a) (hp : p.Prime) (lt : q<p) (room : 2*q^a≤p^2)
    (value : (exactFormula (q^a*p)).factorization q=t) :
    exactFormula (q^a*p) = q^t*p^2 ∨ exactFormula (q^a*p) = q^t*p^3 := by
  have cop := (Nat.coprime_primes hq hp).mpr lt.ne
  have pos := Nat.pow_pos hq.pos (n:=a)
  have hm := (Nat.one_lt_pow ha.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_right (q^a) hp.pos)
  have factors : (q^a*p).primeFactors = {q,p} := by
    rw [Nat.primeFactors_mul pos.ne' hp.ne_zero,Nat.primeFactors_prime_pow ha.ne' hq,hp.primeFactors]
    simp
  have mq : q ∈ (q^a*p).primeFactors := by rw [factors]; simp
  have mp : p ∈ (q^a*p).primeFactors := by rw [factors]; simp
  obtain ⟨h,least⟩ := formula_period _ hm
  have exp : (q^a*p).factorization p = 1 := by
    rw [Nat.factorization_mul pos.ne' hp.ne_zero,add_apply,hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (cop.pow_left a).symm)]
  have compl : ordCompl[p] (q^a*p) = q^a := by rw [exp,pow_one,Nat.mul_div_cancel _ hp.pos]
  have v := transfer_bounds (k:=1) hm mp (by rw [compl];exact room)
  rw [exp,pow_one,formula_odd_prime p hp (hq.two_le.trans_lt lt),Nat.factorization_pow_self hp] at v
  have eq : exactFormula (q^a*p) = q^t*p^(exactFormula (q^a*p)).factorization p := by
    conv => lhs;rw [exactFormula,factors,Finset.prod_pair lt.ne,exponent_eq hm h.1 least mq,
      exponent_eq hm h.1 least mp,value]
  rcases (show (exactFormula (q^a*p)).factorization p=2 ∨
      (exactFormula (q^a*p)).factorization p=3 by omega) with x|x
  · exact Or.inl (eq.trans (by rw [x]))
  exact Or.inr (eq.trans (by rw [x]))

theorem square_options (hq : q.Prime) (odd : 2<q) (hp : p.Prime) (big : 12*q+4≤p) :
    let V := q^(5+(Nat.clog q (p+1)-1))
    exactFormula (q^2*p) = V*p^2 ∨ exactFormula (q^2*p) = V*p^3 := by
  intro V
  have room := Nat.pow_le_pow_left (show 2*q≤p by omega) 2
  rw [mul_pow] at room
  exact options hq (by decide : 0<2) hp (by omega) (by omega) (square hq odd hp big)

theorem cube_options (hq : q.Prime) (odd : 2<q) (hp : p.Prime) (big : 12*q+4≤p) (many : 2*q^2≤p) :
    let V := q^(cubeExponent q+(Nat.clog q (p+1)-1))
    exactFormula (q^3*p) = V*p^2 ∨ exactFormula (q^3*p) = V*p^3 := by
  intro V
  have room := Nat.mul_le_mul many (show q≤p by omega)
  rw [mul_assoc,←pow_succ,←pow_two] at room
  exact options hq (by decide : 0<3) hp (by omega) room (cube hq odd hp big many)

theorem binary_options (ha : 0<a) (hp : p.Prime) (big : 17≤p) (room : 2*2^a≤p^2) :
    let V := 2^(2*a-2+Nat.clog 2 (p+1))
    exactFormula (2^a*p) = V*p^2 ∨ exactFormula (2^a*p) = V*p^3 :=
  options Nat.prime_two ha hp (by omega) room (BinaryLift.exact_two ha hp big)

#print axioms options
#print axioms square_options
#print axioms cube_options
#print axioms binary_options
end Torus.Block
