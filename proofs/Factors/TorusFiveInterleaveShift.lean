import TorusFiveInterleaveSave
namespace Torus.Interleave
variable {a k p:ℕ}

theorem smaller_period (ha:3≤a) (hp:p.Prime) (big:5≤p) (long:Nat.clog 2 p≤k)
    (room:2*a*2^a≤(a+1)*p^(k+1)) :
    SetPeriod (2^a*p) (2^(2*a-2+Nat.clog 2 (p+1))*p^(2+k)) := by
  have pos := Nat.pow_pos Nat.prime_two.pos (n:=a)
  have hm := (Nat.one_lt_pow (by omega : a≠0) Nat.prime_two.one_lt).trans_le
    (Nat.le_mul_of_pos_right (2^a) hp.pos)
  have factors : (2^a*p).primeFactors = {2,p} := by
    rw [Nat.primeFactors_mul pos.ne' hp.ne_zero,Nat.primeFactors_prime_pow (by omega : a≠0)
      Nat.prime_two,hp.primeFactors]
    simp
  have mq : 2 ∈ (2^a*p).primeFactors := by rw [factors]; simp
  have mp : p ∈ (2^a*p).primeFactors := by rw [factors]; simp
  obtain ⟨h,least⟩ := formula_period _ hm
  let V := 2^a*p
  have eq : exactFormula V = 2^(exactFormula V).factorization 2*p^(exactFormula V).factorization p := by
    unfold V
    conv => lhs;rw [exactFormula,factors,Finset.prod_pair (by omega : 2≠p),
      exponent_eq hm h.1 least mq,exponent_eq hm h.1 least mp]
  have dvd : exactFormula V ∣ 2^(2*a-2+Nat.clog 2 (p+1))*p^(2+k) := by
    rw [eq]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ (BinaryLift.upper (by omega) hp (by omega)))
      (pow_dvd_pow _ (save ha hp (by omega) long room))
  obtain ⟨q,hq⟩ := dvd
  rw [setPeriod_iff hm]
  refine ⟨Nat.mul_pos (by positivity) (Nat.pow_pos hp.pos),fun j hj => ?_⟩
  rw [hq]
  exact h.1.multiple hj q

theorem grid40960 : SetPeriod 40960 (2^27*5^7) := by
  have h := smaller_period (a:=13) (p:=5) (k:=5) (by decide) (by decide) (by decide)
    ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)) (by decide)
  rwa [show 2*13-2+Nat.clog 2 (5+1)=27 by decide] at h

theorem grid19 : SetPeriod (2^50*19) (2^103*19^13) := by
  have h := smaller_period (a:=50) (p:=19) (k:=11) (by decide) (by decide) (by decide)
    ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)) (by decide)
  rwa [show 2*50-2+Nat.clog 2 (19+1)=103 by decide] at h

#print axioms smaller_period
#print axioms grid40960
#print axioms grid19
end Torus.Interleave
