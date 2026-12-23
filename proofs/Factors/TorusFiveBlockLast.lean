import TorusFiveBlockWindow

namespace Torus.Block
open Pencil
variable {a p k t : ℕ}

theorem binary_end (ha : 2≤a) (hp : p.Prime) (odd : 2<p)
    (room : (2*a+1)*2^a ≤ (a+1)*p^(k+1)) :
    (exactFormula (2^a*p)).factorization p ≤ 2+k ↔
      tau (2^a*p) (2^(2*a-1)*p^(2+k)) = 2*(2^a*p) := by
  have pos : 0<a := by omega
  have co := (Nat.coprime_primes Nat.prime_two hp).mpr odd.ne
  have density := PrimeBudget.density Nat.prime_two pos (a-2)
  rw [show a+(a-2)=2*a-2 by omega,show 2-1=1 by decide,mul_one,mul_one,
    Nat.sub_add_cancel ha] at density
  have sm : tau (2^a) (2^(2*a-2)) ≤ p^(k+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
    apply le_trans _ room
    have le := Nat.mul_le_mul_left (a+1) (show tau (2^a) (2^(2*a-2)) ≤
      tau (2^a) (2^(2*a-2))-2^a+2^a by omega)
    rw [mul_add] at le
    rw [show 2*a+1=a+(a+1) by omega,add_mul]
    exact le.trans (Nat.add_le_add_right density _)
  have he : heightIndex 2 a = 2*a-1 := by
    rw [heightIndex,formula_binary a pos,Nat.factorization_pow_self Nat.prime_two]
  have peak : tau (2^a) (2^(2*a-1))=2*2^a := (power_full_iff Nat.prime_two pos).mpr he.le
  rw [window Nat.prime_two pos hp odd co sm]
  constructor
  · intro h
    rw [h _ (by omega) (by omega),peak]
    ring
  intro got i lo hi
  rw [show i=2*a-1 by omega,peak,got]
  ring

theorem binary_test (ha : 2≤a) (hp : p.Prime) (big : 17≤p)
    (room : (2*a+1)*2^a ≤ (a+1)*p) :
    let V := 2^(2*a-2+Nat.clog 2 (p+1))
    exactFormula (2^a*p) = V*p^2 ↔ tau (2^a*p) (2^(2*a-1)*p^2) = 2*(2^a*p) := by
  intro V
  have odd : 2<p := by omega
  have small : 2^a ≤ p := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
    exact (Nat.mul_le_mul_right _ (show a+1≤2*a+1 by omega)).trans room
  have sq : 2*2^a≤p^2 := by rw [pow_two];exact Nat.mul_le_mul odd.le small
  have co := (Nat.coprime_primes Nat.prime_two hp).mpr odd.ne
  have zero : V.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
    (hp.coprime_iff_not_dvd.mp (co.symm.pow_right _))
  have vk : V≠0 := by unfold V;positivity
  have e := binary_end (k:=0) ha hp odd (by simpa using room)
  rw [add_zero] at e
  rw [←e]
  have cases : exactFormula (2^a*p)=V*p^2 ∨ exactFormula (2^a*p)=V*p^3 :=
    binary_options (by omega) hp big sq
  constructor
  · intro eq
    rw [eq,Nat.factorization_mul vk (by have := hp.pos;positivity),add_apply,zero,
      Nat.factorization_pow_self hp,zero_add]
  intro low
  rcases cases with eq|eq
  · exact eq
  rw [eq,Nat.factorization_mul vk (by have := hp.pos;positivity),add_apply,zero,
    Nat.factorization_pow_self hp,zero_add] at low
  omega

theorem width496 : exactFormula 496 = 1968128 ↔ tau 496 123008=992 :=
  binary_test (a:=4) (p:=31) (by decide) (by decide) (by decide) (by decide)

#print axioms binary_end
#print axioms binary_test
#print axioms width496
end Torus.Block
