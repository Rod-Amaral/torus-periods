import TorusFiveArborOrbitRayPowerExample
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

def Away (q b a:ℕ):Prop:=
  16*2^a+q^b<16*(q*q^b) ∧ 16*(q*q^b)+q^b<16*2^(a+1)

def Almost (q b k:ℕ):Prop:=
  16*2^k≤16*(q*q^b)+q^b ∧ 16*(q*q^b)≤16*2^k+q^b

theorem near_pow (Q:0<q) (H:¬∃a,Away q b a):∃k,Almost q b k:=by
  let a:=Nat.log 2 (q*q^b)
  have L:2^a≤q*q^b:=Nat.pow_log_le_self _ (by positivity)
  have U:q*q^b<2^(a+1):=Nat.lt_pow_succ_log_self (by decide) _
  by_cases V:16*(q*q^b)≤16*2^a+q^b
  · exact ⟨a,by omega,V⟩
  have B:=not_exists.mp H a
  unfold Away at B
  exact ⟨a+1,by omega,by omega⟩

theorem almost_gap (Q:q.Prime) (odd:2<q) (H:Almost q b k) (B:Almost q (b+1) j):False:=by
  have V:=Nat.mul_le_mul_left q H.1
  have W:=Nat.mul_le_mul_left q H.2
  rw [Nat.mul_add,mul_left_comm q 16,mul_left_comm q 16] at V W
  rw [Almost,pow_succ'] at B
  have E:=Nat.le_mul_of_pos_left (q^b) Q.pos
  have L:=H.2
  have G:=Nat.mul_le_mul_right (2^k) odd.le
  have K:0<2^k:=by positivity
  have Y:2^k<2^j:=by omega
  have Z:k≤j:=le_of_not_gt (fun e=>Y.not_ge (Nat.pow_le_pow_right (by decide) e.le))
  obtain ⟨v,C⟩:=pow_dvd_pow 2 Z
  have R:q=v:=by
    rcases lt_trichotomy q v with h|h|h
    · have X:=Nat.mul_le_mul_right (2^k) (show q+1≤v from h)
      rw [add_mul,one_mul,mul_comm v,←C] at X
      omega
    · exact h
    have X:=Nat.mul_le_mul_right (2^k) (show v+1≤q from h)
    rw [add_mul,one_mul,mul_comm v,←C] at X
    omega
  subst v
  have D:¬q∣2^j:=Q.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes Q Nat.prime_two).mpr odd.ne').pow_right _)
  exact D ⟨2^k,C.trans (mul_comm ..)⟩

theorem away_pair (Q:q.Prime) (odd:2<q) (b:ℕ):
    (∃a,Away q b a) ∨ ∃a,Away q (b+1) a:=by
  by_contra! h
  obtain ⟨k,E⟩:=near_pow Q.pos (not_exists.mpr h.1)
  obtain ⟨j,F⟩:=near_pow Q.pos (not_exists.mpr h.2)
  exact almost_gap Q odd E F

end Torus.Duplex.Ridge.Palette
