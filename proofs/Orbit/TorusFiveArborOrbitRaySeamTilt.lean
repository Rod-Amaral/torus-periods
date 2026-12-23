import TorusFiveArborOrbitRaySeamThreshold
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}

open Torus.High
variable {D A K B N:ℕ}


def Tilt (d x y:ℕ):Prop:=(d+1)*y≤d*x ∧ d*x≤(d+2)*y

theorem tilt_pair (Q:q.Prime) (O:2<q) (D:2≤d):
    ∃u v:ℕ,q^u≠2^v ∧ close (4*d) (q^u) (2^v):=by
  obtain ⟨u,U,G⟩:=matching (by decide:0<2) (by omega:0<4*d) Q.pos 0
  obtain ⟨v,V⟩:=G 2 Nat.prime_two.mem_primeFactors_self
  refine ⟨u,v,?_,V⟩
  intro E
  have P:q∣2^v:=by rw [←E];exact dvd_pow_self _ (by omega)
  have C:=(Nat.coprime_primes Q Nat.prime_two).mpr O.ne'
  exact Q.coprime_iff_not_dvd.mp (C.pow_right _) P

theorem tilt_up (D:2≤d) (H:y<x) (Y:0<y) (G:4*d*x≤(4*d+1)*y) (U:0<u)
    (start:u≤v):∃n:ℕ,Tilt d (u*x^n) (v*y^n):=by
  have E:=cross_nat H Y (show 0<d*u by exact Nat.mul_pos (by omega) U) ((d+1)*v)
  let N:=Nat.find E
  have W:(d+1)*v*y^N<d*u*x^N:=Nat.find_spec E
  refine ⟨N,by nlinarith only [W],?_⟩
  have F:0<N:=by
    by_contra! h
    rw [show N=0 by omega,pow_zero,pow_zero] at W
    nlinarith only [W,Nat.mul_le_mul_left d start,Nat.zero_le v]
  have Z:¬(d+1)*v*y^(N-1)<d*u*x^(N-1):=
    Nat.find_min E (show N-1<N by omega)
  have L:=Nat.mul_le_mul (le_of_not_gt Z) G
  have B:(d+1)*(4*d+1)≤(d+2)*(4*d):=by nlinarith
  rw [show N=(N-1)+1 by omega,pow_succ x,pow_succ y]
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*d by omega)
  nlinarith only [L,Nat.mul_le_mul_right (v*y^(N-1)*y) B]

theorem tilt_down (D:2≤d) (H:x<y) (X:0<x) (G:4*d*y≤(4*d+1)*x) (V:0<v)
    (start:2*v≤u):∃n:ℕ,Tilt d (u*x^n) (v*y^n):=by
  have E:=cross_nat H X (show 0<(d+2)*v by positivity) (d*u)
  let N:=Nat.find E
  have W:d*u*x^N<(d+2)*v*y^N:=Nat.find_spec E
  refine ⟨N,?_,by nlinarith only [W]⟩
  have F:0<N:=by
    by_contra! h
    rw [show N=0 by omega,pow_zero,pow_zero] at W
    nlinarith only [W,Nat.mul_le_mul_left d start,Nat.mul_le_mul_right v D]
  have Z:¬d*u*x^(N-1)<(d+2)*v*y^(N-1):=
    Nat.find_min E (show N-1<N by omega)
  have L:=Nat.mul_le_mul (le_of_not_gt Z) (Nat.le_refl (4*d*x))
  have B:(d+1)*(4*d+1)≤(d+2)*(4*d):=by nlinarith
  rw [show N=(N-1)+1 by omega,pow_succ x,pow_succ y]
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*d by omega)
  nlinarith only [L,Nat.mul_le_mul_right (v*y^(N-1)*x) B,
    Nat.mul_le_mul_left ((d+1)*v*y^(N-1)) G]

end Torus.Duplex.Ridge.Palette
