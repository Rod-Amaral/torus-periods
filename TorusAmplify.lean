import TorusLeast
import Mathlib.NumberTheory.Divisors

/-!
# One prime at a time

For m = r p^a, the exponent of p in the least period is the first level b
at which *all* caps on the complementary width can be amplified in size
by a factor of p^a. Only divisors of the smaller period P(r) are needed.
-/

namespace Torus

variable {m n p a b r s L : ℕ}

theorem prime_of_period (hp : p.Prime) (hd : p ∣ period m) : p ∣ m := by
  by_contra hn
  have cop : p.Coprime (period m) := by
    unfold period
    apply Finset.prod_induction _ (p.Coprime) (fun _ _ h g => h.mul_right g) (Nat.coprime_one_right _)
    intro q hq
    have e := Nat.mem_primeFactors.mp hq
    exact ((Nat.coprime_primes hp e.1).mpr (by rintro rfl; exact hn e.2.1)).pow_right _
  exact hp.coprime_iff_not_dvd.mp cop hd

/-- At height s p^b the cap size can never exceed p^a times the base size. -/
theorem amplify_bound (hp : p.Prime) (hr : 0 < r) (hs : 0 < s)
    (co : (r*s).Coprime p) (a b : ℕ) :
    tau (r*p^a) (s*p^b) ≤ p^a * tau r s := by
  obtain ⟨_,h,le⟩ := upper hr hs (Nat.pow_pos hp.pos (n := a)) (Nat.pow_pos hp.pos (n := b))
    ((co.pow_right a).mul_right (co.pow_right b))
    (tau_spec (Nat.mul_pos hr (Nat.pow_pos hp.pos)) (Nat.mul_pos hs (Nat.pow_pos hp.pos)))
  exact le.trans (Nat.mul_le_mul_left _ (le_tau hr h))

def Amplifies (r p a b : ℕ) : Prop :=
  ∀ s ∈ (period r).divisors, tau (r*p^a) (s*p^b) = p^a * tau r s

theorem divisor_coprime (hp : p.Prime) (co : r.Coprime p)
    (hd : s ∈ (period r).divisors) : (r*s).Coprime p := by
  exact co.mul_left (hp.coprime_iff_not_dvd.mpr fun h =>
    hp.coprime_iff_not_dvd.mp co.symm (prime_of_period hp (h.trans (Nat.mem_divisors.mp hd).1))).symm

/-- Transfer from the complementary divisor table to every p-free height. -/
theorem Amplifies.up (h : Amplifies r p a b) (hp : p.Prime) (hr : 0 < r)
    (hs : 0 < s) (co : (r*s).Coprime p) (hm : 1 < r*p^a)
    {k : ℕ} (hk : b ≤ k) : tau (r*p^a) (s*p^k) = p^a * tau r s := by
  refine le_antisymm (amplify_bound hp hr hs co a k) ?_
  have hd := Nat.gcd_dvd_right s (period r)
  have he := h _ (Nat.mem_divisors.mpr ⟨hd,(period_pos r).ne'⟩)
  rw [tau_gcd_period stabilize strip r s hr hs, ← he]
  exact mono_height hm (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hs) (Nat.pow_pos hp.pos))
    (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (pow_dvd_pow _ hk))

private theorem at_bound (hp : p.Prime) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
    (co : (r*s).Coprime p) :
    tau (r*p^a) (s*p^(Nat.clog p (2*r) + cost p a)) = p^a * tau r s :=
  stabilize _ _ _ _ _ _ hp ha hr hs co (Nat.le_pow_clog hp.one_lt _) le_rfl

theorem amplifies_ceiling (hp : p.Prime) (hr : 0 < r) (ha : 0 < a) (co : r.Coprime p) :
    Amplifies r p a (Nat.clog p (2*r) + cost p a) := by
  intro s hd
  exact at_bound hp hr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos r))
    ha (divisor_coprime hp co hd)

theorem amplifies_of_period (hp : p.Prime) (hr : 0 < r) (ha : 0 < a) (co : r.Coprime p)
    (hm : 1 < r*p^a) (hL : IsPeriod (r*p^a) L) (hb : L.factorization p ≤ b) :
    Amplifies r p a b := by
  intro s hd
  have hs := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos r)
  have cr := divisor_coprime hp co hd
  refine le_antisymm (amplify_bound hp hr hs cr a b) ?_
  rw [← at_bound hp hr hs ha cr, hL.reduce hm (Nat.mul_pos hs (Nat.pow_pos hp.pos))]
  apply mono_height hm (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hs (Nat.pow_pos hp.pos)))
  apply (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
  apply Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp
    (Nat.gcd_dvd_left (p^(Nat.clog p (2*r) + cost p a)) L)
  rw [hj]
  exact pow_dvd_pow _ (((hp.pow_dvd_iff_le_factorization hL.1.ne').mp
    (hj ▸ Nat.gcd_dvd_right _ _)).trans hb)

/-- If saturation holds at b, replace just the p-part of any period by p^b. -/
theorem Amplifies.clip (h : Amplifies r p a b) (hp : p.Prime) (hr : 0 < r)
    (co : r.Coprime p) (hm : 1 < r*p^a) (hL : IsPeriod (r*p^a) L) :
    IsPeriod (r*p^a) (ordCompl[p] L * p^b) := by
  have red (n : ℕ) (hn : 0 < n) :
      tau (r*p^a) n = tau (r*p^a) (Nat.gcd n (ordCompl[p] L * p^b)) := by
    apply le_antisymm _ (mono_height hm (Nat.gcd_pos_of_pos_left _ hn) (Nat.gcd_dvd_left _ _))
    let s := ordCompl[p] n
    let j := min (n.factorization p) b
    have hs : 0 < s := Nat.ordCompl_pos p hn.ne'
    have cs : s.Coprime p := (Nat.coprime_ordCompl hp hn.ne').symm
    have de : s * p^(n.factorization p) = n := Nat.div_mul_cancel (Nat.ordProj_dvd n p)
    have eq : tau (r*p^a) n = tau (r*p^a) (s*p^j) := by
      rcases le_total (n.factorization p) b with hl|hl
      · rw [show j = n.factorization p from min_eq_left hl, de]
      · rw [show j = b from min_eq_right hl, h.up hp hr hs (co.mul_left cs) hm le_rfl]
        exact (congrArg (tau (r*p^a)) de.symm).trans (h.up hp hr hs (co.mul_left cs) hm hl)
    rw [eq, hL.reduce hm (Nat.mul_pos hs (Nat.pow_pos hp.pos))]
    apply mono_height hm (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hs (Nat.pow_pos hp.pos)))
    apply Nat.dvd_gcd
    · exact (Nat.gcd_dvd_left _ _).trans
        ((Nat.mul_dvd_mul_left s (pow_dvd_pow p (min_le_left _ _))).trans (dvd_of_eq de))
    · apply (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
      apply Nat.mul_dvd_mul
      · exact Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.gcd_dvd_right _ _) fun hd =>
          hp.coprime_iff_not_dvd.mp cs.symm (hd.trans (Nat.gcd_dvd_left _ _))
      · exact (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow _ (min_le_right _ _))
  refine ⟨Nat.mul_pos (Nat.ordCompl_pos _ hL.1.ne') (Nat.pow_pos hp.pos),fun n hn => ?_⟩
  rw [red _ (Nat.add_pos_left hn _), Nat.gcd_add_self_left, ← red _ hn]

theorem amplification_iff (hp : p.Prime) (hr : 0 < r) (ha : 0 < a) (co : r.Coprime p)
    (hm : 1 < r*p^a) (hL : IsPeriod (r*p^a) L)
    (least : ∀ M, IsPeriod (r*p^a) M → L ∣ M) :
    Amplifies r p a b ↔ L.factorization p ≤ b := by
  refine ⟨fun h => ?_,amplifies_of_period hp hr ha co hm hL⟩
  have hM := h.clip hp hr co hm hL
  have ht := Nat.ordCompl_pos p hL.1.ne'
  have le := (Nat.factorization_le_iff_dvd hL.1.ne' hM.1.ne').mpr (least _ hM) p
  simpa only [Nat.factorization_mul ht.ne' (pow_ne_zero b hp.ne_zero),
    add_apply,Nat.factorization_ordCompl,Finsupp.erase_same, hp.factorization_pow,
    Finsupp.single_eq_same,zero_add] using le

#print axioms amplification_iff
end Torus
