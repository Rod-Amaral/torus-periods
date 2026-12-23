import TorusFiveArborOrbitRayCutComparisons
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}


/-- Binary capacity below the ordinary product bound can suffice. -/
theorem blend_binary (P:p.Prime) (Q:q.Prime) (big:17≤q) (large:12*q+4≤p)
    (level:Nat.clog q (p+1)=b)
    (wide:129*(d+8*q)+257≤p)
    (gap:q^(b-1)+d<p+1)
    (price:q*(p+1)≤2^(a+1)+d+1)
    (budget:p+1+(q-1)*(2*(p+1)-q^b)≤2^(a+1)):
    (exactFormula (2*q*p)).factorization 2≤a+1:=by
  let w:=2*(p+1)-q^b
  let y:=p+1-w
  have B:p+1≤q^b:=by rw [←level];exact Nat.le_pow_clog Q.one_lt _
  have E:w+y=p+1:=by unfold y w;omega
  have G:w+y*2^1≤q^Nat.clog q (p+1):=by
    unfold y w
    rw [level,pow_one]
    omega
  have J:w*q^1+y≤2^(a+1):=by
    rw [pow_one]
    have X:w*q=w+(q-1)*w:=by rw [←one_add_mul,show 1+(q-1)=q by omega,mul_comm]
    rw [X,add_right_comm,E]
    exact budget
  have U:Nat.Coprime p 2:=(Nat.coprime_primes P Nat.prime_two).mpr (by omega)
  have V:Nat.Coprime q 2:=(Nat.coprime_primes Q Nat.prime_two).mpr (by omega)
  have Z:Nat.Coprime q p:=(Nat.coprime_primes Q P).mpr (by omega)
  have F:Mix.TailBound q 1 p 2 a:=direct_power_tail Q Nat.one_pos P (Or.inr large)
    (d:=d) (by rwa [pow_one]) (by rwa [level]) (by rwa [pow_one])
  have Y:=Mix.mixed_upper Nat.prime_two Nat.one_pos P Q Nat.one_pos
    (by rw [pow_one];exact V.mul_left U) (by rw [pow_one];exact Z)
    (by rw [pow_one,pow_one];omega) (Or.inr large) (k:=a) (by rw [pow_one];omega)
    F E G J
  rw [formula_binary _ Nat.one_pos,Nat.factorization_pow_self Nat.prime_two,
    pow_one,pow_one,mul_comm q 2] at Y
  omega


end Torus.Duplex.Ridge.Palette
