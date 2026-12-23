import TorusFiveArborOrbitRayTwinPack
namespace Torus.Near.Trit.Twin
open Digits Duplex Finset Ovals
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z N:ℕ} {I J:Type}
local notation "F" => ZMod 3


open High
theorem prime_gain (P:p.Prime) (W:129*d+257≤p) (K:2*(p+1)≤2^a)
    (H:3*(p+1)≤tau (3*p) (3^(b+1)*p)+d):
    2*tau (3*p) (3^(b+1)*p)≤tau (6*p) (2^a*3^(b+1)*p):=by
  have B:=direct_upper P W H
  have J:3*(p+1)≤10*3^b:=by unfold limit at B;omega
  have C:Nat.Coprime 6 p:=by
    rw [show 6=2*3 by decide]
    exact ((Nat.coprime_primes Nat.prime_two P).mpr (by omega)).mul_left
      ((Nat.coprime_primes Nat.prime_three P).mpr (by omega))
  apply (Nat.mul_le_mul_left 2 B).trans
  rw [←plane p P (by omega)] at K J ⊢
  exact transfer P.pos P.pos (C.mul_right C) J K

theorem gain (P:p.Prime) (W:129*d+257≤p) (K:2*(p+1)≤2^a)
    (S:0<s) (C:(3*s).Coprime p)
    (H:3*(p+1)≤tau (3*p) (s*p)+d):
    2*tau (3*p) (s*p)≤tau (6*p) (s*p*2^a):=by
  have J:=reduce Nat.prime_three P S (C.of_dvd_left (dvd_mul_left ..)) 1
  rw [pow_one] at J
  rw [J] at H ⊢
  have E:Nat.Coprime 3 p:=C.of_dvd_left (dvd_mul_right ..)
  have V:=E.mul_left (E.pow_left (s.factorization 3))
  have X:=primary_labels P (Nat.ordProj_pos s 3) (Trit.separated_three W) (V.mul_right V) H
  have G:=Tall.label_capacity Nat.prime_three Nat.one_pos (show 2≤p+1-d by omega)
    (k:=s.factorization 3)
  rw [pow_one,formula_odd_prime _ Nat.prime_three (by decide),Nat.factorization_pow_self Nat.prime_three] at G
  have Y:=G.mp X
  have D:0<s.factorization 3:=by omega
  have Y:=Nat.ordProj_pos s 3
  have V:=mono_height (by omega:1<6*p) (Nat.mul_pos (Nat.mul_pos Y P.pos) (Nat.pow_pos Nat.prime_two.pos (n:=a)))
    (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right (Nat.ordProj_dvd s 3) p) (2^a))
  obtain ⟨b,R⟩:=Nat.exists_eq_add_of_le D
  apply le_trans _ V
  change 2*tau (3*p) (3^s.factorization 3*p)≤tau (6*p) (3^s.factorization 3*p*2^a)
  rw [R,add_comm 1] at H ⊢
  rw [mul_comm _ (2^a),←mul_assoc]
  exact prime_gain P W K H

end Torus.Near.Trit.Twin
