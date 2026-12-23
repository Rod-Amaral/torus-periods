import TorusFiveRidgeLimit
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

open Extension

theorem factors (hq:q.Prime) : (2*q).primeFactors = {2,q} := by
  rw [Nat.primeFactors_mul (by decide) hq.ne_zero,Nat.prime_two.primeFactors,hq.primeFactors]
  simp

theorem family (hq:q.Prime) (odd:2<q) (large:12*q+4≤p) :
    ∀ r∈(2*q).primeFactors,Linear.Range r p := by
  rw [factors hq]
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  exact Or.inr (by omega)

theorem clean (hq:q.Prime) (odd:2<q) : Nat.Coprime (2*2^a) (q*q^b) := by
  rw [←pow_succ',←pow_succ']
  exact (((Nat.coprime_primes Nat.prime_two hq).mpr odd.ne).pow_left _).pow_right _

theorem hit_iff (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p) :
    tau (2*q*p) (2^a*q^b*p)=2*q*(p+1) ↔ Labels (2*q) (2^a*q^b) (p+1) := by
  have C := Nat.coprime_of_lt_prime (n:=2*q) (by omega) (by omega) hp
  have H := C.symm.mul_left (((C.of_dvd_right (dvd_mul_right 2 q)).symm.pow_left a).mul_left
    ((C.of_dvd_right (dvd_mul_left q 2)).symm.pow_left b))
  exact plane_iff_labels hp (by omega) (by omega) (by positivity) (family hq odd large) (H.mul_right H)

theorem binary (ht:2≤t) (e:t≤2^a) : Labels 2 (2^a) t := by
  have h := (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr e
  have n := Nat.clog_pos (by decide:1<2) (show 1<t by omega)
  apply (Tall.label_capacity Nat.prime_two Nat.one_pos ht).mpr
  rw [formula_binary 1 Nat.one_pos,Nat.factorization_pow_self Nat.prime_two]
  omega

theorem odd_labels (hq:q.Prime) (odd:2<q) (ht:2≤t) (e:t≤q^b) :
    Labels q (q^(b+1)) t := by
  have h := (Nat.clog_le_iff_le_pow hq.one_lt).mpr e
  have n := Nat.clog_pos hq.one_lt (show 1<t by omega)
  have L := Tall.label_capacity (k:=b+1) hq Nat.one_pos ht
  rw [pow_one] at L
  apply L.mpr
  rw [formula_odd_prime _ hq odd,Nat.factorization_pow_self hq]
  omega

theorem high_two (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (w:q*(p+1)≤2^a) (h:p+1≤q^b) : tau (2*q*p) (2^a*q^(b+1)*p)=2*q*(p+1) := by
  apply (hit_iff hp hq odd large).mpr
  have l := Nat.le_mul_of_pos_left (p+1) hq.pos
  have W := binary (by omega:2≤q*(p+1)) w
  have Y := odd_labels hq odd (by omega:2≤p+1) h
  have g := Mix.mix (u:=0) (v:=p+1) (clean (a:=a) (b:=b+1) hq odd)
    (by simpa [mul_comm] using W) (by simpa using Y)
  simpa using g

theorem high_q (hp:p.Prime) (hq:q.Prime) (odd:2<q) (large:12*q+4≤p)
    (w:p+1≤2^a) (h:2*(p+1)≤q^b) : tau (2*q*p) (2^a*q^(b+1)*p)=2*q*(p+1) := by
  apply (hit_iff hp hq odd large).mpr
  have W := binary (by omega:2≤p+1) w
  have Y := odd_labels hq odd (by omega:2≤2*(p+1)) h
  have g := Mix.mix (u:=p+1) (v:=0) (clean (a:=a) (b:=b+1) hq odd)
    (by simpa using W) (by simpa [mul_comm] using Y)
  simpa using g
end Torus.Duplex.Ridge
