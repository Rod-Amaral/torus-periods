import TorusDirections
import TorusAmplify

/-!
# An unconditional divisibility bound

Every period M at width m satisfies m² ∣ 2M. The binary loss of one
factor is sharp on the entire sequence of powers of two.
-/
namespace Torus

variable {p a b m n L : ℕ}

private theorem transpose_le (hm : 0 < m) (hn : 0 < n) : tau m n ≤ tau n m := by
  obtain ⟨f,h⟩ := tau_spec hm hn
  apply le_tau hn
  refine ⟨fun i => ((f i).2,(f i).1),?_⟩
  intro i j k ij ik jk
  rintro ⟨u,v,x,y,hx,hy,hz,hw⟩
  exact h i j k ij ik jk ⟨u,v,y,x,hy,hx,hw,hz⟩

theorem transpose_tau (hm : 0 < m) (hn : 0 < n) : tau m n = tau n m :=
  le_antisymm (transpose_le hm hn) (transpose_le hn hm)

theorem one_column (hm : 0 < m) : tau m 1 = 2 := by
  rw [transpose_tau hm Nat.one_pos]
  refine le_antisymm (by simpa using tau_bound 1 m) (le_tau Nat.one_pos ?_)
  exact ⟨fun _ => (0,0), fun _ _ _ a b c => by omega⟩

/-- An independent obstruction for each exact prime-power factor. -/
theorem full_component (hm : 1 < m) (hL : IsPeriod m L) (hpm : p ∈ m.primeFactors) :
    tau (ordProj[p] m) (ordProj[p] L) = 2 * ordProj[p] m := by
  obtain ⟨hp,hd,hm0⟩ := Nat.mem_primeFactors.mp hpm
  have hr := Nat.ordCompl_pos p hm0
  have ha := hp.factorization_pos_of_dvd hm0 hd
  have co := (Nat.coprime_ordCompl hp hm0).symm
  have de : ordCompl[p] m * ordProj[p] m = m := Nat.div_mul_cancel (Nat.ordProj_dvd m p)
  have he := amplifies_of_period hp hr ha co (by rwa [de]) (by rwa [de] : IsPeriod _ L)
    (le_refl (L.factorization p)) 1 (Nat.one_mem_divisors.mpr (period_pos _).ne')
  have ca := Nat.ordProj_pos m p
  have cb := Nat.ordProj_pos L p
  have cop := (co.symm.pow_left (L.factorization p)).mul_left
    (co.symm.pow_left (m.factorization p))
  rw [one_mul,one_column hr, Nat.mul_comm (ordCompl[p] m),
    transpose_tau (Nat.mul_pos ca hr) cb,strip _ _ _ cb ca hr cop,transpose_tau cb ca,
    Nat.mul_comm _ 2] at he
  exact he

def floorExp (p a : ℕ) := 2*a - (if p = 2 then 1 else 0)

theorem full_lower (hp : p.Prime) (ha : 0 < a) (full : tau (p^a) (p^b) = 2*p^a) :
    floorExp p a ≤ b := by
  have hab : a ≤ b := by
    apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
    rw [← full,transpose_tau (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos)]
    exact tau_bound _ _
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hab
  have hc := tau_spec (Nat.pow_pos hp.pos (n:=a)) (Nat.pow_pos hp.pos (n:=a+h))
  rw [full] at hc
  obtain ⟨f,cap⟩ := hc
  have bound := Shear.price hp ha cap
  have pp : p^a = p*p^(a-1) := by
    conv => lhs; rw [show a = (a-1)+1 by omega,pow_succ']
  have pos := Nat.pow_pos hp.pos (n:=a-1)
  have two := Nat.mul_le_mul_right (p^(a-1)) hp.two_le
  unfold floorExp
  split
  next e =>
    have w : p^a-p^(a-1) = p^(a-1) := by rw [pp]; rw [e]; omega
    rw [w,← Nat.succ_mul] at bound
    have := Nat.le_of_mul_le_mul_right bound pos
    omega
  next e =>
    have gt := Nat.mul_lt_mul_of_pos_right (show 2 < p by have := hp.two_le; omega) pos
    have lt : p^(a-1) < p^a-p^(a-1) := by omega
    have u := bound.trans_lt (Nat.add_lt_add_left lt (h*(p^a-p^(a-1))))
    rw [← Nat.succ_mul] at u
    have := Nat.lt_of_mul_lt_mul_right u
    omega

theorem component_lower (hm : 1 < m) (hL : IsPeriod m L) (hpm : p ∈ m.primeFactors) :
    floorExp p (m.factorization p) ≤ L.factorization p := by
  obtain ⟨hp,hd,hm0⟩ := Nat.mem_primeFactors.mp hpm
  exact full_lower hp (hp.factorization_pos_of_dvd hm0 hd) (full_component hm hL hpm)

theorem square_dvd_twice (hm : 1 < m) (hL : IsPeriod m L) : m^2 ∣ 2*L := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by omega))
    (mul_ne_zero (by decide) hL.1.ne')).mp
  intro p
  rw [Nat.factorization_pow,Nat.factorization_mul (by decide : 2 ≠ 0) hL.1.ne',
    add_apply,smul_apply,smul_eq_mul]
  by_cases he : p ∈ m.primeFactors
  · have le := component_lower hm hL he
    unfold floorExp at le
    split at le
    next h =>
      subst p
      rw [Nat.prime_two.factorization_self]
      omega
    · omega
  · have zero : m.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      simp only [Nat.mem_primeFactors,not_and,ne_eq] at he
      tauto
    rw [zero,mul_zero]
    exact Nat.zero_le _

#print axioms square_dvd_twice
end Torus
