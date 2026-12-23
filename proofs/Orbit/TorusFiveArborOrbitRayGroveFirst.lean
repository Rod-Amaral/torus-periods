import TorusFiveArborOrbitRayGroveClose
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


def Ready (r q:ℕ):Prop :=
  ∀l∈r.primeFactors,∃i:ℕ,close (64*r) q ((r+1)*l^i)

theorem ready_prime (R:2≤r) (N:ℕ):
    ∃q:ℕ,N<q ∧ r<q ∧ q.Prime ∧ Ready r q:=by
  obtain ⟨L,F⟩:=short_prime (256*r) (by omega)
  obtain ⟨n,M,B⟩:=matching (by omega:0<r) (by omega:0<256*r) Nat.prime_two.pos (N+L)
  have D:n<2^n:=Nat.lt_pow_self Nat.prime_two.one_lt
  let y:=(r+1)*2^n
  have K:2^n≤y:=Nat.le_mul_of_pos_left _ (by omega)
  have J:r+1≤y:=Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨q,Q,I,H⟩:=F y (by omega)
  have A:close (256*r) q y:=by
    unfold close
    rw [add_mul,one_mul,add_mul,one_mul]
    rw [Nat.mul_sub] at H
    constructor
    · omega
    exact (Nat.mul_le_mul_left _ I.le).trans (Nat.le_add_right ..)
  refine ⟨q,by omega,by omega,Q,fun l G=>?_⟩
  obtain ⟨i,S⟩:=B l G
  refine ⟨i,?_⟩
  rw [show 256*r=4*(64*r) by ring] at S A
  exact close.trans (by omega) A (S.scale (r+1))

theorem second_scale (R:2≤r) (U:Ready r q) (H:aligned r (64*r) (q^k))
    (D:l∈r.primeFactors):
    ∃j:ℕ,close (16*r) (q^(k+1)) ((r+1)*l^j):=by
  obtain ⟨i,B⟩:=U l D
  obtain ⟨s,Y⟩:=H l D
  rw [show 64*r=4*(16*r) by ring] at B Y
  refine ⟨i+s,?_⟩
  rw [pow_succ' q k,pow_add,←mul_assoc]
  exact close.mul (by omega) B Y
end Torus.High
