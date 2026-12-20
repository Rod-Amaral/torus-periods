import TorusLeast

/-!
# Reduction of the least period to the sharp transition

This part needs no finite geometry. Once the value at heights qᵏp has
a sharp transition, clipping the exponents gives the period. Conversely
every period must contain both prime powers, as witnessed by the two
strict increases when the corresponding exponent reaches its threshold.
-/
namespace Torus

private theorem height_one {m : ℕ} (hm : 0 < m) : tau m 1 = 2 := by
  refine le_antisymm ?_ (le_tau hm ⟨fun _ => (0,0), ?_⟩)
  · obtain ⟨f,h⟩ := tau_spec hm Nat.one_pos
    by_contra! hlt
    let i : Fin (tau m 1) := ⟨0, by omega⟩
    let j : Fin (tau m 1) := ⟨1, by omega⟩
    let k : Fin (tau m 1) := ⟨2,hlt⟩
    apply h i j k (by simp [i,j]) (by simp [i,k]) (by simp [j,k])
    refine ⟨(f j).1-(f i).1, (f k).1-(f i).1, 1, 0, ?_, ?_, ?_, ?_⟩ <;>
      simp [Int.ModEq]
  · intro i j k ij ik jk
    omega

private theorem high_q {q k : ℕ} (hq : q.Prime) (hk : 2 ≤ k) :
    tau q (q^k) = 2*q := by
  have eq := stabilize 1 1 q 1 k 1 hq Nat.one_pos Nat.one_pos Nat.one_pos
    (by simp) (by simpa using hq.two_le) (by unfold cost; split <;> omega)
  simpa [height_one Nat.one_pos, Nat.mul_comm q 2] using eq

private theorem high_p {q p b k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : 2*q < p) (hb : 2 ≤ b) :
    tau (q*p) (q^k*p^b) = p * tau q (q^k) := by
  have hqp := (Nat.coprime_primes hq hp).mpr (show q ≠ p by omega)
  have eq := stabilize q (q^k) p 1 b 1 hp Nat.one_pos hq.pos (Nat.pow_pos hq.pos)
    (hqp.mul_left (hqp.pow_left k)) (by simpa using hlt.le)
    (by unfold cost; split <;> omega)
  simpa using eq

private theorem low_p {q p k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : 2*q < p) (hk : 2 ≤ k) :
    tau (q*p) (q^k) = q * 2 := by
  have hqp := (Nat.coprime_primes hq hp).mpr (show q ≠ p by omega)
  have eq := factor p 1 q 1 k 1 hq Nat.one_pos hp.pos Nat.one_pos
    (by simpa using hqp.symm) (by rw [height_one hp.pos,pow_one]; exact hq.two_le)
    (by unfold cost; split <;> omega)
  simpa [height_one hp.pos, Nat.mul_comm p q] using eq

private theorem clip_both {q p K : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : 2*q < p)
    (hK : 2 ≤ K) (tr : ∀ k : ℕ, tau (q*p) (q^k*p) = q*(p+1) ↔ K ≤ k) (k b : ℕ) :
    tau (q*p) (q^k*p^b) = tau (q*p) (q^min k K*p^min b 2) := by
  rcases b with _ | _ | b
  · simp only [pow_zero,mul_one,Nat.zero_min]
    rcases le_total k K with l|l
    · rw [min_eq_left l]
    · rw [min_eq_right l,low_p hp hq hlt (hK.trans l),low_p hp hq hlt hK]
  · simp only [Nat.zero_add, show min 1 2 = 1 from rfl, pow_one]
    rcases le_total k K with l|l
    · rw [min_eq_left l]
    · rw [min_eq_right l,(tr k).mpr l,(tr K).mpr le_rfl]
  · have hb : 2 ≤ b+2 := by omega
    rw [min_eq_right hb,high_p hp hq hlt hb,high_p hp hq hlt le_rfl]
    rcases le_total k K with l|l
    · rw [min_eq_left l]
    · rw [min_eq_right l,high_q hq (hK.trans l),high_q hq hK]

private theorem gcd_powers (q a b : ℕ) :
    Nat.gcd (q^a) (q^b) = q^min a b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,Nat.gcd_eq_left (pow_dvd_pow q h)]
  · rw [min_eq_right h,Nat.gcd_eq_right (pow_dvd_pow q h)]

private theorem gcd_mixed {q p : ℕ} (co : q.Coprime p) (k b K : ℕ) :
    Nat.gcd (q^k*p^b) (q^K*p^2) = q^min k K*p^min b 2 := by
  apply Nat.dvd_antisymm
  · apply (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
    rw [((co.symm.pow_left 2).pow_right k).gcd_mul_right_cancel_right,
      ((co.pow_left K).pow_right b).gcd_mul_left_cancel_right, gcd_powers, gcd_powers]
  · exact Nat.dvd_gcd
      (Nat.mul_dvd_mul (pow_dvd_pow _ (min_le_left _ _)) (pow_dvd_pow _ (min_le_left _ _)))
      (Nat.mul_dvd_mul (pow_dvd_pow _ (min_le_right _ _)) (pow_dvd_pow _ (min_le_right _ _)))

private theorem reduce_semiprime {q p K : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : 2*q < p)
    (hK : 2 ≤ K) (tr : ∀ k : ℕ, tau (q*p) (q^k*p) = q*(p+1) ↔ K ≤ k)
    (n : ℕ) (hn : 0 < n) :
    tau (q*p) n = tau (q*p) (Nat.gcd n (q^K*p^2)) := by
  let k := n.factorization q
  let b := (ordCompl[q] n).factorization p
  let r := ordCompl[p] (ordCompl[q] n)
  have he : n = q^k*p^b*r := by
    unfold r k b
    rw [Nat.mul_assoc, Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]
  have hs := Nat.ordCompl_pos q hn.ne'
  have hr := Nat.ordCompl_pos p hs.ne'
  have cq : q.Coprime r := (Nat.coprime_ordCompl hq hn.ne').of_dvd_right
    (Nat.ordCompl_dvd _ _)
  have cp : p.Coprime r := Nat.coprime_ordCompl hp hs.ne'
  have hx : r.Coprime (q^K*p^2) := ((cq.pow_left K).mul_left (cp.pow_left 2)).symm
  have co := (Nat.coprime_primes hq hp).mpr (show q ≠ p by omega)
  rw [he, hx.gcd_mul_right_cancel, gcd_mixed co,
      strip _ _ r (Nat.mul_pos hq.pos hp.pos)
        (Nat.mul_pos (Nat.pow_pos hq.pos) (Nat.pow_pos hp.pos)) hr
        ((cq.mul_left cp).mul_left ((cq.pow_left k).mul_left (cp.pow_left b)))]
  exact clip_both hq hp hlt hK tr k b

/-- A strict increase from p^(e-1)r to p^e r forces p^e to divide every period.
No coprimality of r with p is needed. -/
private theorem jump {m p e r M : ℕ} (hm : 1 < m) (hp : p.Prime) (hr : 0 < r)
    (inc : tau m (p^(e-1)*r) < tau m (p^e*r)) (h : IsPeriod m M) :
    p^e ∣ M := by
  by_contra hn
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^e) M)
  have hjm : p^j ∣ M := hj' ▸ Nat.gcd_dvd_right (p^e) M
  have jne : j ≠ e := fun he => hn (he ▸ hjm)
  have hd : Nat.gcd (p^e*r) M ∣ p^(e-1)*r := by
    apply (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
    rw [hj']
    exact Nat.mul_dvd_mul (pow_dvd_pow p (by omega)) (Nat.gcd_dvd_left _ _)
  have pos := Nat.mul_pos (Nat.pow_pos hp.pos (n:=e)) hr
  rw [h.reduce hm pos] at inc
  exact Nat.not_lt_of_le (mono_height hm (Nat.gcd_pos_of_pos_left _ pos) hd) inc

/-- The transition at heights qᵏp determines the least positive period. -/
theorem exact_of_transition (q p : ℕ) (hq : q.Prime) (hp : p.Prime) (hlt : 2*q < p)
    (tr : ∀ k : ℕ, tau (q*p) (q^k*p) = q*(p+1) ↔ Nat.clog q (p+1) + cost q 1 ≤ k) :
    IsLeast {M | IsPeriod (q*p) M} (q^(Nat.clog q (p+1) + cost q 1)*p^2) := by
  let K := Nat.clog q (p+1) + cost q 1
  have hK : 2 ≤ K := by
    have hc : ¬ Nat.clog q (p+1) ≤ 1 := by
      rw [Nat.clog_le_iff_le_pow hq.one_lt,pow_one]
      omega
    unfold K
    omega
  have hm : 1 < q*p := hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have hc := (Nat.coprime_primes hq hp).mpr (show q ≠ p by omega)
  have hk := Nat.pow_pos hq.pos (n:=K)
  have ht : tau (q*p) (q^K*p) = q*(p+1) := (tr K).mpr le_rfl
  change IsLeast _ (q^K*p^2)
  constructor
  · have hpos := Nat.mul_pos hk (Nat.pow_pos hp.pos (n:=2))
    have red := reduce_semiprime hq hp hlt hK tr
    refine ⟨hpos, fun n hn => ?_⟩
    rw [red _ (Nat.add_pos_left hn _),Nat.gcd_add_self_left, ← red _ hn]
  · intro M h
    apply Nat.le_of_dvd (show 0 < M from h.1)
    apply ((hc.pow_left K).pow_right 2).mul_dvd_of_dvd_of_dvd
    · apply jump hm hq hp.pos _ h
      have m := mono_height hm (Nat.mul_pos (Nat.pow_pos hq.pos (n:=K-1)) hp.pos)
        (Nat.mul_dvd_mul_right (pow_dvd_pow q (Nat.sub_le K 1)) p)
      apply lt_of_le_of_ne m
      intro he
      have hbad : K ≤ K-1 := (tr _).mp (he.trans ht)
      omega
    · apply jump hm hp hk _ h
      rw [Nat.mul_comm (p^2), show 2-1 = 1 from rfl, pow_one, Nat.mul_comm p,
        ht, high_p hp hq hlt le_rfl, high_q hq hK]
      rw [show p*(2*q) = q*(2*p) by ring]
      exact Nat.mul_lt_mul_of_pos_left (by have := hp.one_lt; omega) hq.pos

end Torus
