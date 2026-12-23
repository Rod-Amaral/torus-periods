import TorusFiveArborOrbitRayCircleIndex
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


theorem Data.reflect (H:(v+w)*u-v*w=R.d):R.point v*R.point w=R.point u:=by
  have E:=congrArg emb H
  rw [map_sub,map_mul,map_add,map_mul,←R.root] at E
  unfold point
  rw [div_mul_div_comm,div_eq_div_iff (mul_ne_zero (R.den v) (R.den w)) (R.den u)]
  linear_combination 2*R.t*E

theorem Data.opposite (H:v*w=R.d):R.point w= -R.point v:=by
  have E:=congrArg emb H
  rw [map_mul,←R.root] at E
  unfold point
  rw [←neg_div,div_eq_div_iff (R.den w) (R.den v)]
  linear_combination 2*E

theorem Data.square (H:u*(w^2+R.d)=2*R.d*w):R.point w^2= -R.point u:=by
  have E:=congrArg emb H
  rw [map_mul,map_add,map_pow,map_mul,map_mul,map_ofNat,←R.root] at E
  unfold point
  rw [div_pow,←neg_div,div_eq_div_iff (pow_ne_zero _ (R.den w)) (R.den u)]
  linear_combination 2*E

theorem Data.escape (E:R.coord u=R.frame.a ∨ R.coord u=R.frame.b) (w:K):
    u*(w^2+R.d)≠2*R.d*w:=by
  intro H
  have G:=R.square H
  have T:R.c^(2*R.coord w)=R.c^(n+R.coord u):=by
    rw [mul_comm,pow_mul,pow_add,R.coord_spec,R.coord_spec,R.middle,neg_one_mul,G]
  have F:=Nat.ModEq.of_dvd (show 2∣2*n from dvd_mul_right _ _) (R.power T)
  change 2*R.coord w%2=(n+R.coord u)%2 at F
  have :=(R.frame.shape _ E).2.2
  omega

end
end Torus.Duplex.Circle
