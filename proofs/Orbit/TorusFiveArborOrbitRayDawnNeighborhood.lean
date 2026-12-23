import TorusFiveArborOrbitRayDawnView
namespace Torus.Duplex.Ridge.Dawn
open Finset
open scoped Classical Pointwise
noncomputable section
variable {G:Type} [Group G] [Fintype G] {K m n h k d q:ℕ} {S T X Y B:Finset G} {x y z g:G}


omit [Fintype G] in
theorem neighborhood (T B:Finset G) (M:0<T.card) (H:16≤K)
    (L:T.card^2≤K^2*(∑g∈B,count T g)):
    ∃y∈T,T.card≤K^3*(left T B y).card ∧
      16*(faults T B K (left T B y)).card≤(left T B y).card^2:=by
  by_contra! R
  let f y:=(left T B y).card
  let a y:=(faults T B K (left T B y)).card
  have P (y) (Y:y∈T):K^6*f y^2≤T.card^2+16*(K^6*a y):=by
    by_cases I:T.card≤K^3*f y
    · have C:=Nat.mul_le_mul_left (K^6) (R y Y I).le
      change K^6*f y^2≤K^6*(16*a y) at C
      nlinarith only [C,Nat.zero_le (T.card^2)]
    have C:=Nat.pow_le_pow_left (lt_of_not_ge I).le 2
    rw [mul_pow,←pow_mul] at C
    exact C.trans (Nat.le_add_right _ _)
  have E:=sum_le_sum (s:=T) P
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,←mul_sum] at E
  have Q:K^6*(∑y∈T,f y^2)≤17*T.card^3:=by
    have B:K^6*(∑y∈T,a y)≤T.card^3:=fault_total T B K
    nlinarith only [B,E]
  rw [←degree] at L
  have W:T.card^4≤K^4*(T.card*(∑y∈T,f y^2)):=by
    have C:=Nat.pow_le_pow_left L 2
    rw [mul_pow,←pow_mul,←pow_mul] at C
    exact C.trans (Nat.mul_le_mul_left (K^4) (cauchy T f))
  have V:K^2*T.card^4≤17*T.card^4:=by
    have C:=Nat.mul_le_mul_left (K^2) W
    nlinarith only [C,Nat.mul_le_mul_left T.card Q]
  have :=Nat.le_of_mul_le_mul_right V (pow_pos M _)
  nlinarith

end
end Torus.Duplex.Ridge.Dawn
