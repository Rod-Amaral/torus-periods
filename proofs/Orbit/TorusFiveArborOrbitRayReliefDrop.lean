import TorusFiveArborOrbitRayReliefSharp
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem odd_drop (Q:q.Prime) (O:2<q) (P:p.Prime) (large:12*q+4≤p)
    (V:q^b<p+1) (Z:p+1≤q^(b+1)) (D:q^(b+1)<2*(p+1))
    (W:129*(2*(p+1)-q^(b+1)+16)+257≤p)
    (H:2^(Nat.clog 2 (p+1)-1)+(2*(p+1)-q^(b+1))<p+1)
    (U:p+1+(2*(p+1)-q^(b+1))*(q-1)≤2^Nat.clog 2 (p+1)):
    (exactFormula (2*q*p)).factorization q=b+2:=by
  let d:=2*(p+1)-q^(b+1)
  let u:=p+1-d
  have E:129*(d+8*2^1)+257≤p:=W
  have T:2^1*(p+1)≤q^(b+1)+d+1:=by rw [pow_one];unfold d;omega
  have L:u+d=p+1:=by unfold u d;omega
  have X:u+d*q^1≤2^(Nat.clog 2 (p+1)):=by
    rw [pow_one,show q=1+(q-1) by omega,Nat.mul_add d,mul_one,←add_assoc,L]
    exact U
  have Y:u*2^1+d≤q^(b+1):=by rw [pow_one];unfold u d;omega
  have A:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two P).mpr (by omega)
  have B:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two Q).mpr (by omega)
  have C:Nat.Coprime p q:=(Nat.coprime_primes P Q).mpr (by omega)
  have G:=direct_power_mix Q Nat.one_pos P Nat.prime_two Nat.one_pos
    (by rw [pow_one];exact B.mul_left C) (by rwa [pow_one])
    (by rw [pow_one,pow_one];omega) (Or.inl ⟨rfl,by omega⟩) (Or.inr large)
    E H T L X Y V
  rw [pow_one,pow_one,formula_odd_prime _ Q (by omega),Nat.factorization_pow_self Q] at G
  omega

end Torus.Duplex.Ridge.Palette
