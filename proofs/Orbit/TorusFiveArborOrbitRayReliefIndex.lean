import TorusFiveArborOrbitRayRelief
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem Relief.large (F:Relief q p a b):12*q+4≤p:=by
  have :=F.room
  omega

theorem Relief.q_index (F:Relief q p a b):
    (exactFormula (2*q*p)).factorization q=b+2:=by
  have :=F.big
  have :=F.large
  have Q:=F.qprime
  have P:=F.prime
  let d:=2*(p+1)-q^(b+1)
  let u:=p+1-d
  obtain ⟨V,Z,G,U⟩:=F.bounds
  have D:=F.low
  have R:=F.room
  rw [mul_assoc 256] at R
  have J:=Nat.le_mul_of_pos_left d Q.pos
  have W:129*(d+8*2^1)+257≤p:=by unfold d at *;omega
  have H:2^(Nat.clog 2 (p+1)-1)+d<p+1:=by rw [F.dyadic,Nat.add_sub_cancel];exact G
  have T:2^1*(p+1)≤q^(b+1)+d+1:=by rw [pow_one];unfold d;omega
  have L:u+d=p+1:=by unfold u d;omega
  have X:u+d*q^1≤2^(Nat.clog 2 (p+1)):=by rw [pow_one,F.dyadic];unfold u d;omega
  have Y:u*2^1+d≤q^(b+1):=by rw [pow_one];unfold u d;omega
  have A:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have B:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  have C:Nat.Coprime p q:=(Nat.coprime_primes P Q).mpr (by omega)
  have E:=direct_power_mix Q Nat.one_pos P Nat.prime_two Nat.one_pos
    (by rw [pow_one];exact B.mul_left C) (by rwa [pow_one])
    (by rw [pow_one,pow_one];omega) (Or.inl ⟨rfl,by omega⟩) (Or.inr F.large)
    W H T L X Y V
  rw [pow_one,pow_one,formula_odd_prime _ Q (by omega),Nat.factorization_pow_self Q] at E
  omega

end Torus.Duplex.Ridge.Palette
