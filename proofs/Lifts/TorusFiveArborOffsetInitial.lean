import TorusFiveArborOffsetParity
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

namespace Scale
variable {u v w:ℕ}

theorem power_delta (D:2^v∣p-1) (r:ℕ):(2:ℤ)^v∣(p:ℤ)^r-1:=by
  have P:1≤p:=(Fact.out:p.Prime).pos
  have S:((2:ℤ)^v)∣(p:ℤ)-1:=by
    exact (show (2:ℤ)^v∣((p-1:ℕ):ℤ) by exact_mod_cast D) |>.trans
      (dvd_of_eq (by rw [Nat.cast_sub P,Nat.cast_one]))
  simpa only [one_pow] using S.trans (sub_dvd_pow_sub_pow (p:ℤ) 1 r)

theorem initial (L:r≤h):
    delta p h r=3*((p:ℤ)^r-1)-2*((p:ℤ)^h-1):=by
  have Q:p^r<base (p^h):=by
    have:=Nat.pow_le_pow_right (Fact.out:p.Prime).pos L
    unfold base
    omega
  rw [delta,rem,Nat.mod_eq_of_lt Q,base]
  push_cast
  ring

theorem first (L:r≤h) (D:2^v∣p-1):(2:ℤ)^v∣delta p h r:=by
  rw [initial L]
  exact dvd_sub (dvd_mul_of_dvd_right (power_delta D _) _)
    (dvd_mul_of_dvd_right (power_delta D _) _)

theorem first_exact (H:0<h) (D:2^v∣p-1) (N:¬2^(v+1)∣p-1):
    ¬(2:ℤ)^(v+1)∣delta p h 1:=by
  intro T
  have J (s:ℕ):(2:ℤ)^(v+1)∣2*((p:ℤ)^s-1):=by
    rw [pow_succ']
    exact mul_dvd_mul_left _ (power_delta D s)
  rw [initial H,pow_one] at T
  have L:=dvd_sub (dvd_add T (J h)) (J 1)
  apply N
  have E:((2:ℤ)^(v+1))∣((p-1:ℕ):ℤ):=by
    rw [Nat.cast_sub (Fact.out:p.Prime).pos,Nat.cast_one]
    convert L using 1
    ring
  exact_mod_cast E

#print axioms first_exact

end Scale

end Torus.Compression.Sums
