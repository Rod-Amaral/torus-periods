import TorusFivePackRange
import TorusFiveInterleaveShift
namespace Torus.Interleave
open Pencil
variable {m a h k p j:ℕ}

theorem packed_middle (ha:0<a) (hp:p.Prime) (odd:2<p) (long:2*Nat.clog 2 p≤extent 0 (k+1))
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
  · have hm := (Nat.one_lt_pow ha.ne' (by decide : 1<2)).trans_le
      (Nat.le_mul_of_pos_right (2^a) hp.pos)
    have yes : HasSet (2^a*p) (2^(2*a-1)*p^(2+k)) (2*(2^a*p)) :=
      (compressed_threshold ha hp.pos co (Nat.le_pow_clog (by decide) _) long
        (by rw [show 2+k=k+1+1 by omega];positivity : 0<2^(2*a-1)*p^(2+k))
        (by rw [show 2+k=k+1+1 by omega];exact dvd_mul_left _ _)).mpr (dvd_mul_right _ _)
    have got := (tau_isGreatest hm (Nat.mul_pos (by positivity) (Nat.pow_pos hp.pos))).2 yes
    have peak : tau (2^a) (2^(2*a-1))=2*2^a := (power_full_iff Nat.prime_two ha).mpr he.le
    rw [peak,show p*(2*2^a)=2*(2^a*p) by ring]
    exact le_antisymm (tau_bound _ _) got
  exact h i l e

theorem packed_save (ha:3≤a) (hp:p.Prime) (odd:2<p) (long:2*Nat.clog 2 p≤extent 0 (k+1))
    (room:2*a*2^a≤(a+1)*p^(k+1)) :
    (exactFormula (2^a*p)).factorization p ≤ 2+k := by
  have small := Nat.le_of_mul_le_mul_left ((penultimate ha).trans room) (Nat.succ_pos a)
  exact (packed_middle (by omega) hp odd long small).mpr fun i l u => by omega

theorem packed_period (ha:3≤a) (hp:p.Prime) (big:5≤p) (long:2*Nat.clog 2 p≤extent 0 (k+1))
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
      (pow_dvd_pow _ (packed_save ha hp (by omega) long room))
  obtain ⟨q,hq⟩ := dvd
  rw [setPeriod_iff hm]
  refine ⟨Nat.mul_pos (by positivity) (Nat.pow_pos hp.pos),fun j hj => ?_⟩
  rw [hq]
  exact h.1.multiple hj q


theorem full31 (ha:0<a) {r:ℕ} (hr:0<r) (cop:Nat.Coprime 2 r)
    (bound:r≤2^31) {n:ℕ} (hn:0<n) (dv:r^12∣n) :
    HasSet (2^a*r) n (2*(2^a*r)) ↔ 2^(2*a-1)∣n :=
  compressed_threshold (k:=11) ha hr cop bound (by decide) hn dv

theorem grid181 : SetPeriod (2^59*181) (2^124*181^9) := by
  have long : Nat.clog 2 181≤8 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
  have size : 2*Nat.clog 2 181≤extent 0 (7+1) :=
    (Nat.mul_le_mul_left 2 long).trans (by decide)
  have h := packed_period (a:=59) (p:=181) (k:=7) (by decide) (by decide +kernel) (by decide)
    size (by decide)
  rwa [show 2*59-2+Nat.clog 2 (181+1)=124 by decide] at h

#print axioms packed_middle
#print axioms packed_save
#print axioms packed_period
#print axioms full31
#print axioms grid181
end Torus.Interleave
