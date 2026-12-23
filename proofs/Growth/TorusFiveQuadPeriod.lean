import TorusFiveQuadRange
namespace Torus.Interleave
open Pencil
variable {m a h k p j:ℕ}

theorem start_middle (ha:0<a) (hp:p.Prime) (odd:2<p) (long:tau (2^a*p) (2^(2*a-1)*p^(2+k))=2*(2^a*p))
    (tiny:tau (2^a) (2^j) ≤ p^(k+1)) :
    (exactFormula (2^a*p)).factorization p ≤ 2+k ↔
      ∀ i:ℕ, j < i → i < 2*a-1 →
        tau (2^a*p) (2^i*p^(2+k)) = p*tau (2^a) (2^i) := by
  have co := (Nat.coprime_primes Nat.prime_two hp).mpr odd.ne
  rw [Block.window Nat.prime_two ha hp odd co tiny]
  have he : heightIndex 2 a = 2*a-1 := by
    rw [heightIndex,formula_binary a ha,Nat.factorization_pow_self Nat.prime_two]
  rw [he]
  refine ⟨fun h i l u => h i l u.le,?_⟩
  intro h i l u
  rcases u.eq_or_lt with rfl|e
  · have peak : tau (2^a) (2^(2*a-1))=2*2^a := (power_full_iff Nat.prime_two ha).mpr he.le
    rw [peak,show p*(2*2^a)=2*(2^a*p) by ring]
    exact long
  exact h i l e

theorem start_save (ha:3≤a) (hp:p.Prime) (odd:2<p) (long:tau (2^a*p) (2^(2*a-1)*p^(2+k))=2*(2^a*p))
    (room:2*a*2^a≤(a+1)*p^(k+1)) :
    (exactFormula (2^a*p)).factorization p ≤ 2+k := by
  have small := Nat.le_of_mul_le_mul_left ((penultimate ha).trans room) (Nat.succ_pos a)
  exact (start_middle (by omega) hp odd long small).mpr fun i l u => by omega

theorem start_period (ha:3≤a) (hp:p.Prime) (big:5≤p) (long:tau (2^a*p) (2^(2*a-1)*p^(2+k))=2*(2^a*p))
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
      (pow_dvd_pow _ (start_save ha hp (by omega) long room))
  obtain ⟨q,hq⟩ := dvd
  rw [setPeriod_iff hm]
  refine ⟨Nat.mul_pos (by positivity) (Nat.pow_pos hp.pos),fun j hj => ?_⟩
  rw [hq]
  exact h.1.multiple hj q


theorem new19 : SetPeriod (2^16*19) (2^35*19^5) := by
  have full:=quad_full (a:=16) (r:=19) (t:=5) (by decide) (by decide) (by decide) (by decide)
  have h:=start_period (a:=16) (p:=19) (k:=3) (by decide) (by decide) (by decide) full (by decide)
  rwa [show 2*16-2+Nat.clog 2 (19+1)=35 by decide] at h

theorem new193 : SetPeriod (2^37*193) (2^80*193^6) := by
  have full:=hybrid_full (a:=37) (r:=193) (t:=8) (l:=2) (n:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h:=start_period (a:=37) (p:=193) (k:=4) (by decide) (by decide +kernel) (by decide)
    full (by decide)
  rwa [show 2*37-2+Nat.clog 2 (193+1)=80 by decide] at h

#print axioms start_middle
#print axioms start_save
#print axioms start_period
#print axioms new19
#print axioms new193
end Torus.Interleave
