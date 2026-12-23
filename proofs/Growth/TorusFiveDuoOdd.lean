import TorusFiveDuoPeriod
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Torus.Stack Torus.Strips Torus.Distribution
variable {q:ℕ}

theorem large_prime (hq:q.Prime) (b:q<p) (big:43≤q) :
    (exactFormula (2*q*p)).factorization p=if p<4*q then 3 else 2:=by
  have hp:=Tree.prime p
  have cp:=(Nat.coprime_primes Nat.prime_two hp).mpr (show 2<p by omega).ne
  have co:=cp.mul_left ((Nat.coprime_primes hq hp).mpr b.ne)
  have w:1<2*q:=by omega
  split
  next low=>
    apply jump w co (by omega) (by nlinarith)
    rw [single_prime hq big,twice_primes hq b big,ite_eq_left low]
    rw [show 2*q^2*p^2=2*(q*p)^2 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by have:=hp.pos;positivity)
  next high=>
    exact le_antisymm (Stack.upper (by omega:0<2*q) co (by omega) (j:=0)
      (by rw [zero_add,pow_one];omega)) (Stack.lower (by omega) co (by omega))

theorem middle_prime (hq:q.Prime) (b:q<p) (big:43≤q) (low:p<4*q) :
    (exactFormula (2*q*p)).factorization q=3:=by
  let _:Fact q.Prime:=⟨hq⟩
  have hp:=Tree.prime p
  have cq:=(Nat.coprime_primes Nat.prime_two hq).mpr (show 2<q by omega).ne
  have co:=cq.mul_left ((Nat.coprime_primes hp hq).mpr b.ne')
  rw [mul_right_comm 2 q p]
  apply jump (by omega:1<2*p) co (by omega) (by nlinarith)
  rw [mul_right_comm 2 p q,single_prime hp (by omega),twice_primes hq b big,ite_eq_left low]
  rw [show 2*p^2*q^2=2*(q*p)^2 by ring]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by have:=hp.pos;positivity)

#print axioms large_prime
#print axioms middle_prime

end
end Torus.Mirror.Spin.Duo
