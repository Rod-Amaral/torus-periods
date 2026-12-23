import TorusFiveArborOrbitRayCircleData
namespace Torus.Duplex.Circle
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {n m k i j l a b:ℕ}

variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
local notation "L" => AlgebraicClosure (ZMod q)
local notation "emb" => algebraMap (ZMod q) (AlgebraicClosure (ZMod q))
variable {u v w t x y:ZMod q}

variable (R:Data q n)


def Data.point (x:K):L:=(emb x+R.t)/(emb x-R.t)

theorem Data.num (x:K):emb x+R.t≠0:=by
  intro E
  apply R.den (-x)
  rw [map_neg]
  linear_combination -E

theorem Data.zero:R.point 0= -1:=by
  unfold point
  rw [map_zero,zero_add,zero_sub,div_neg,div_self R.t_ne]

theorem Data.off (x:K):R.point x≠1:=by
  intro H
  have E:emb x+R.t=emb x-R.t:=(div_eq_one_iff_eq (R.den x)).mp H
  exact mul_ne_zero R.two_ne R.t_ne (by linear_combination E)

theorem Data.inject:Function.Injective R.point:=by
  intro x y H
  have E:=(div_eq_div_iff (R.den x) (R.den y)).mp H
  apply (emb).injective
  apply mul_left_cancel₀ (mul_ne_zero R.two_ne R.t_ne)
  linear_combination -E

theorem Data.cycle (x:K):R.point x^(2*n)=1:=by
  have T:emb x^q=emb x:=by rw [←map_pow,ZMod.pow_card]
  rw [R.length,point,pow_succ,div_pow,add_pow_char,sub_pow_char,T,R.frobenius,
    ←sub_eq_add_neg,sub_neg_eq_add,div_mul_div_comm,mul_comm (emb x-R.t),
    div_self (mul_ne_zero (R.num x) (R.den x))]

theorem Data.middle:R.c^n= -1:=by
  apply (sq_eq_one_iff.mp (show (R.c^n)^2=1 by
    rw [←pow_mul,mul_comm n 2,R.prim.pow_eq_one])).resolve_left
  intro H
  have N:=R.pos
  exact (by omega:n≠0) (R.prim.pow_inj (by omega:n<2*n) (by omega:0<2*n)
    (H.trans (pow_zero _).symm))

theorem Data.power {i j:ℕ} (H:R.c^i=R.c^j):i%(2*n)=j%(2*n):=by
  have N:=R.pos
  apply R.prim.pow_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  rwa [R.prim.eq_orderOf,pow_mod_orderOf,pow_mod_orderOf]

end
end Torus.Duplex.Circle
