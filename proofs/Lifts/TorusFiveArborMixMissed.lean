import TorusFiveArborMixMeasure
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

theorem algebra {P K S T D r:ℤ} (HP:0<P) (HS:0<S) (HT:0<T)
    (HK:0≤K) (HD:0≤D) (TP:T≤P) (M:P≤D*S)
    (L:r≤T*(3*P-S^2)) (E:r^2≤S*((2*K^3+3)*T*(P*S*(P-S))+4*P^2*T^2)):
    T≤(2*K^3+9+4*D)*D^2:=by
  have B:T^2*S^4≤r^2+6*P*T^2*S^2:=by
    linarith only [sq_nonneg (r+T*S^2),
      mul_le_mul_of_nonneg_left L (show 0≤2*T*S^2 by positivity)]
  have C:T*S^2≤(2*K^3+9+4*D)*P^2:=by
    apply le_of_mul_le_mul_left _ (show 0<T*S^2 by positivity)
    linarith only [B,E,
      mul_le_mul_of_nonneg_left TP (show 0≤6*P*T*S^2 by positivity),
      mul_le_mul_of_nonneg_left (TP.trans M) (show 0≤4*P^2*T*S by positivity),
      show 0≤(2*K^3+3)*T*P*S^3 by positivity]
  apply le_of_mul_le_mul_right _ (show 0<S^2 by positivity)
  have R:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ HP.le M 2)
    (show 0≤2*K^3+9+4*D by positivity)
  rw [mul_pow,←mul_assoc] at R
  exact C.trans R

theorem missed (H:Avoid D S T) (P:2<p) (A:(exceptions D).card≤2) (L:∀z∈T,delta D z≠0)
    (X:2≤k) (Y:p≤k^4) (M:p≤d*S.card):
    T.card≤(2*k^3+9+4*d)*d^2:=by
  obtain ⟨r,R,B⟩:=measure H P A L X Y
  have U:0<S.card:=by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at M;omega
  by_cases N:0<T.card
  · have K:=algebra (by positivity) (by positivity) (by positivity)
      (by positivity) (D:=d) (by positivity) (by exact_mod_cast upper T) (by exact_mod_cast M) R B
    exact_mod_cast K
  omega

#print axioms missed

end
end Torus.Mirror.Spin.Mixing
