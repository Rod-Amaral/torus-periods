import TorusFiveArborOrbitRayBlendPair
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


def inside (x y:ℕ):Prop:=21*y≤20*x ∧ 10*x≤11*y

theorem up_cross (H:y<x) (Y:0<y) (G:32*x<33*y) (U:0<u)
    (start:u≤v):∃n:ℕ,inside (u*x^n) (v*y^n):=by
  have E:=cross_nat H Y (show 0<20*u by omega) (21*v)
  let N:=Nat.find E
  have W:21*v*y^N<20*u*x^N:=Nat.find_spec E
  refine ⟨N,by nlinarith only [W],?_⟩
  have F:0<N:=by by_contra! h;rw [show N=0 by omega,pow_zero,pow_zero] at W;omega
  have Z:¬21*v*y^(N-1)<20*u*x^(N-1):=
    Nat.find_min E (show N-1<N by omega)
  have D:=Nat.mul_le_mul_right x (le_of_not_gt Z)
  have L:=Nat.mul_le_mul_left (v*y^(N-1)) G.le
  have A:0≤v*y^(N-1)*y:=Nat.zero_le _
  rw [show N=(N-1)+1 by omega,pow_succ x,pow_succ y]
  nlinarith only [D,L,A]

theorem down_cross (H:x<y) (X:0<x) (G:32*y<33*x) (V:0<v)
    (start:2*v≤u):∃n:ℕ,inside (u*x^n) (v*y^n):=by
  have E:=cross_nat H X (show 0<11*v by omega) (10*u)
  let N:=Nat.find E
  have W:10*u*x^N<11*v*y^N:=Nat.find_spec E
  refine ⟨N,?_,by nlinarith only [W]⟩
  have F:0<N:=by by_contra! h;rw [show N=0 by omega,pow_zero,pow_zero] at W;omega
  have Z:¬10*u*x^(N-1)<11*v*y^(N-1):=
    Nat.find_min E (show N-1<N by omega)
  have D:=Nat.mul_le_mul_right x (le_of_not_gt Z)
  have L:=Nat.mul_le_mul_left (v*y^(N-1)) G.le
  have A:0≤v*y^(N-1)*x:=Nat.zero_le _
  rw [show N=(N-1)+1 by omega,pow_succ x,pow_succ y]
  nlinarith only [D,L,A]


end Torus.Duplex.Ridge.Palette
