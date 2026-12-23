import TorusFiveArborOrbitRayCirclePaint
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


theorem Data.avoid (U:u=0 ∨ R.live u) (V:v=0 ∨ R.live v) (E:u≠v) (w:K):
    (v-u)*(w^2-R.tip u)≠(R.tip v-R.tip u)*(w-u):=by
  intro H
  unfold tip at H
  rcases U with rfl|U
  · have LL:=V.resolve_left E.symm
    rw [ite_eq_left rfl,ite_eq_right E.symm] at H
    exact R.escape LL w (by linear_combination H)
  rw [ite_eq_right (R.live_ne U)] at H
  rcases V with rfl|V
  · rw [ite_eq_left rfl] at H
    exact R.escape U w (by linear_combination -H)
  rw [ite_eq_right (R.live_ne V),sub_self,zero_mul] at H
  exact mul_ne_zero (sub_ne_zero.mpr E.symm) (Loom.difference R.ns) H

theorem Data.cap (U:u=0 ∨ R.live u) (V:v=0 ∨ R.live v) (W:w=0 ∨ R.live w)
    (E:u≠v) (F:u≠w) (G:v≠w):
    (v-u)*(R.tip w-R.tip u)≠(R.tip v-R.tip u)*(w-u):=by
  intro H
  have B:=mul_ne_zero (Reflection.twice_nonzero R.odd) R.d_ne
  unfold tip at H
  rcases U with rfl|U
  · rw [ite_eq_left rfl,ite_eq_right E.symm,ite_eq_right F.symm] at H
    exact mul_ne_zero B (sub_ne_zero.mpr G) (by linear_combination H)
  rw [ite_eq_right (R.live_ne U)] at H
  rcases V with rfl|V
  · rw [ite_eq_left rfl,ite_eq_right G.symm] at H
    exact mul_ne_zero B (sub_ne_zero.mpr F.symm) (by linear_combination H)
  rw [ite_eq_right (R.live_ne V)] at H
  rcases W with rfl|W
  · rw [ite_eq_left rfl] at H
    exact mul_ne_zero B (sub_ne_zero.mpr E) (by linear_combination H)
  have :=R.coord_inj.ne E
  have :=R.coord_inj.ne F
  have :=R.coord_inj.ne G
  unfold live at U V W
  omega

end
end Torus.Duplex.Circle
