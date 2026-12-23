import TorusFiveArborOrbitRayCastleExact
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


def bin (w l x:ℕ):=w*x/l^(Nat.log l x)
def close (w x y:ℕ):Prop:=w*x≤(w+1)*y ∧ w*y≤(w+1)*x
def aligned (r w x:ℕ):Prop:=∀l∈r.primeFactors,∃j:ℕ,close w x (l^j)

theorem bin_bounds (L:1<l) (X:0<x) (W:0<w):
    w≤bin w l x ∧ bin w l x<w*l:=by
  have Y:=Nat.pow_log_le_self l X.ne'
  have V:=Nat.lt_pow_succ_log_self L x
  rw [pow_succ] at V
  have B:=Nat.pow_pos (show 0<l by omega) (n:=Nat.log l x)
  constructor
  · exact (Nat.le_div_iff_mul_le B).mpr (Nat.mul_le_mul_left _ Y)
  apply (Nat.div_lt_iff_lt_mul B).mpr
  rw [mul_assoc,mul_comm l]
  exact Nat.mul_lt_mul_of_pos_left V W

theorem bin_order (W:0<w) (L:1<l) (X:0<x) (E:bin w l x=bin w l y):
    w*(x*l^Nat.log l y)≤(w+1)*(y*l^Nat.log l x):=by
  have A:=(Nat.div_lt_iff_lt_mul (show 0<l^Nat.log l x by positivity)).mp
    (show w*x/l^Nat.log l x<bin w l x+1 from Nat.lt_succ_self _)
  have B:=(Nat.le_div_iff_mul_le (show 0<l^Nat.log l y by positivity)).mp
    (show bin w l x≤w*y/l^Nat.log l y from E.le)
  have G:=Nat.mul_lt_mul_of_pos_right A (show 0<l^Nat.log l y by positivity)
  have H:=Nat.mul_le_mul_right (l^Nat.log l x) B
  have J:=Nat.mul_le_mul_right (l^Nat.log l x) (Nat.mul_le_mul_right (l^Nat.log l y)
    (bin_bounds L X W).1)
  have K:=Nat.mul_lt_mul_of_pos_left G W
  apply Nat.le_of_mul_le_mul_left _ W
  nlinarith only [H,J,K,Nat.mul_le_mul_left w H]
end Torus.High
