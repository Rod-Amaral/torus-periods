import TorusFiveArborOrbitRayBlendBand
namespace Torus.Duplex.Ridge.Palette
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l:ℕ}

variable {u v w s x y z:ℕ}


theorem power_pair (Q:q.Prime) (O:2<q):
    ∃u v:ℕ,q^u≠2^v ∧ 32*q^u<33*2^v ∧ 32*2^v<33*q^u:=by
  obtain ⟨i,j,I,X⟩:=band_collision Q.pos
  have H:=band_compare Q.pos X
  have G:=band_compare Q.pos X.symm
  have J:dyad q i≤dyad q j:=Nat.log_mono_right (Nat.pow_le_pow_right Q.pos I.le)
  obtain ⟨u,U⟩:=Nat.exists_eq_add_of_le I.le
  obtain ⟨v,V⟩:=Nat.exists_eq_add_of_le J
  have W:q^u≠2^v:=by
    intro E
    have D:q∣2^v:=by rw [←E];exact dvd_pow_self _ (by omega)
    have C:=(Nat.coprime_primes Q Nat.prime_two).mpr O.ne'
    exact Q.coprime_iff_not_dvd.mp (C.pow_right _) D
  refine ⟨u,v,W,?_⟩
  rw [V,pow_add,U,pow_add] at G H
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=q^i*2^(dyad q i))
    nlinarith only [G]
  apply Nat.lt_of_mul_lt_mul_left (a:=q^i*2^(dyad q i))
  nlinarith only [H]

theorem spread_nat (H:y<x) (n:ℕ):(y+n)*y^n≤y*x^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ,pow_succ]
    have X:=Nat.mul_le_mul_right (y^n) (show (y+(n+1))*y≤(y+n)*x by
      nlinarith only [Nat.mul_le_mul_left (y+n) (show y+1≤x from H),Nat.zero_le n])
    nlinarith only [X,Nat.mul_le_mul_right x ih]

theorem cross_nat (H:y<x) (Y:0<y) (U:0<u) (v:ℕ):∃n:ℕ,v*y^n<u*x^n:=by
  let n:=v*y
  have Z:=spread_nat H n
  have G:v*y^n<x^n:=by
    have B:=Nat.mul_lt_mul_of_pos_right (show v*y<y+n by unfold n;omega) (Nat.pow_pos Y (n:=n))
    apply Nat.lt_of_mul_lt_mul_left (a:=y)
    nlinarith only [Z,B]
  exact ⟨n,G.trans_le (Nat.le_mul_of_pos_left _ U)⟩


end Torus.Duplex.Ridge.Palette
