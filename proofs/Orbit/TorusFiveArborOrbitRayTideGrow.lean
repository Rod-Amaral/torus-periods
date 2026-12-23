import TorusFiveArborOrbitRayTideTwice
namespace Torus.Duplex.Ridge.Tide
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}


theorem boost {a b c d :ℤ} (P:0<a) (D:0<d) (H:32*d^2≤b)
    (J:b*a≤4*d*(-c)) {e:ℤ} (S:c^2≤(e+b*a)*a):
    b^2*a≤32*d^2*e:=by
  have B:0≤b:=by nlinarith
  have V:=pow_le_pow_left₀ (mul_nonneg B P.le) J 2
  have W:=mul_le_mul_of_nonneg_left S (show 0≤16*d^2 by positivity)
  have R:=mul_le_mul_of_nonneg_right H (show 0≤b*a^2 by positivity)
  apply le_of_mul_le_mul_right _ P
  nlinarith only [V,W,R]

theorem boost_two {a b c d e:ℤ} (P:0<a) (D:16≤d) (H:0≤e)
    (J:b^2*a≤32*d^2*c) (S:c^2≤e*a):
    b^4*a≤d^7*e:=by
  have V:=pow_le_pow_left₀ (show 0≤b^2*a by positivity) J 2
  have W:=mul_le_mul_of_nonneg_left S (show 0≤1024*d^4 by positivity)
  have R:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by decide:(0:ℤ)≤16) D 3)
    (show 0≤d^4*e*a by positivity)
  apply le_of_mul_le_mul_right _ P
  nlinarith only [V,W,R,show 0≤d^4*e*a by positivity]

theorem boost_three {a b c d e n:ℤ} (P:0<a) (D:16≤d) (B:0<b) (E:0≤e)
    (J:b^4*a≤d^7*c) (S:c^2≤128*e*n^2*a^2) (M:0≤n) (L:n≤d*b):
    b^6≤d^18*e:=by
  have V:=pow_le_pow_left₀ (show 0≤b^4*a by positivity) J 2
  have W:=mul_le_mul_of_nonneg_left S (show 0≤d^14 by positivity)
  have R:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ M L 2)
    (show 0≤128*d^14*e*a^2 by positivity)
  have C:=mul_le_mul_of_nonneg_right (show 128≤d^2 by nlinarith)
    (show 0≤d^16*e*b^2*a^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0<b^2*a^2 by positivity)
  nlinarith only [V,W,R,C]

theorem nonnegative (u:Pt q→ℤ):0≤norm u:=sum_nonneg (fun _ _=>mul_self_nonneg _)

theorem thin.energy_bound (H:thin S) (A:0<norm u) (Z:∑p,u p=0)
    (D:16≤d) (M:q≤d*S.card) (B:32*d^2≤S.card)
    (J:∀g∈S,4*(d:ℤ)*corr u g≤ -norm u):
    S.card^6≤d^18*energy (derived S):=by
  have V:=sum_le_sum (s:=S) J
  have W₀:=avg_dot S id u
  simp only [id_eq] at W₀
  rw [←mul_sum,sum_const,nsmul_eq_mul,←W₀] at V
  have W:=dot_cauchy (avg S id u) u
  rw [off_eq] at W
  have R:=boost A (show (0:ℤ)<d by omega)
    (show 32*(d:ℤ)^2≤S.card by exact_mod_cast B) (by linarith only [V]) W
  have G:=boost_two A (show (16:ℤ)≤d by omega) (nonnegative _) R (dot_cauchy _ _)
  have P:0<S.card:=by nlinarith
  have T:=boost_three A (show (16:ℤ)≤d by omega) (show (0:ℤ)<S.card by omega)
    (by positivity) G (H.sq (nonnegative _) Z) (by positivity) (by exact_mod_cast M)
  exact_mod_cast T

end
end Torus.Duplex.Ridge.Tide
