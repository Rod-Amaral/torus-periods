import TorusFiveInterleaveDensity
namespace Torus.Interleave
open Pencil
variable {m a h k p j:ℕ}

theorem middle (ha:0<a) (hp:p.Prime) (odd:2<p) (long:Nat.clog 2 p≤k)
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
      (threshold_prime ha hp odd (Nat.mul_pos (by positivity) (Nat.pow_pos hp.pos))
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)).mpr (dvd_mul_right _ _)
    have got := (tau_isGreatest hm (Nat.mul_pos (by positivity) (Nat.pow_pos hp.pos))).2 yes
    have peak : tau (2^a) (2^(2*a-1))=2*2^a := (power_full_iff Nat.prime_two ha).mpr he.le
    rw [peak,show p*(2*2^a)=2*(2^a*p) by ring]
    exact le_antisymm (tau_bound _ _) got
  exact h i l e

theorem save (ha:3≤a) (hp:p.Prime) (odd:2<p) (long:Nat.clog 2 p≤k)
    (room:2*a*2^a≤(a+1)*p^(k+1)) :
    (exactFormula (2^a*p)).factorization p ≤ 2+k := by
  have small := Nat.le_of_mul_le_mul_left ((penultimate ha).trans room) (Nat.succ_pos a)
  exact (middle (by omega) hp odd long small).mpr fun i l u => by omega

theorem example5 : (exactFormula 40960).factorization 5 ≤ 7 :=
  save (a:=13) (p:=5) (k:=5) (by decide) (by decide) (by decide)
    ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)) (by decide)

theorem example19 : (exactFormula (2^50*19)).factorization 19 ≤ 13 :=
  save (a:=50) (p:=19) (k:=11) (by decide) (by decide) (by decide)
    ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)) (by decide)

#print axioms middle
#print axioms save
#print axioms example5
#print axioms example19
end Torus.Interleave
