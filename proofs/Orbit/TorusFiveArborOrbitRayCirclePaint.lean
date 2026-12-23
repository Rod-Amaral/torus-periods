import TorusFiveArborOrbitRayCircleIdentity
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


def Data.colour (x:K):Loom.B:=
  if R.frame.paint (R.coord x)=R.frame.paint 0 then 0 else 1

def Data.live (u:K):Prop:=R.coord u=R.frame.a ∨ R.coord u=R.frame.b

theorem Data.live_ne (H:R.live u):u≠0:=by
  intro E
  have P:=(R.frame.shape (R.coord u) H).2.2
  rw [E,R.coord_zero] at P
  omega

theorem Data.colour_distinct (H:R.frame.paint (R.coord u)≠R.frame.paint (R.coord v)):
    R.colour u≠R.colour v:=by
  unfold colour
  exact (by decide : ∀x y z:Loom.B,x≠y →
    (if x=z then (0:Loom.B) else 1)≠(if y=z then (0:Loom.B) else 1)) _ _ _ H

theorem Data.colour_one (H:u=0 ∨ R.live u):R.colour u=1:=by
  have N:=R.pos
  have E:R.frame.paint (R.coord u)≠R.frame.paint 0:=by
    rcases H with rfl|H
    · have P:=R.frame.anti 0 (by omega)
      rw [zero_add,Nat.mod_eq_of_lt (by omega:n<2*n)] at P
      rw [R.coord_zero]
      exact Ne.symm P
    have I:=R.coord_range u
    apply R.frame.flip _ _ I.2 (by omega) (by omega)
    rw [add_zero,Nat.mod_eq_of_lt I.2]
    exact H
  exact ite_eq_right E

theorem Data.colour_live (U:R.live u) (E:v≠w) (H:(v+w)*u-v*w=R.d):
    R.colour v≠R.colour w:=by
  apply R.colour_distinct
  have T:R.c^(R.coord v+R.coord w)=R.c^R.coord u:=by
    rw [pow_add,R.coord_spec,R.coord_spec,R.coord_spec,R.reflect H]
  apply R.frame.flip _ _ (R.coord_range v).2 (R.coord_range w).2 (R.coord_inj.ne E)
  rw [R.power T,Nat.mod_eq_of_lt (R.coord_range u).2]
  exact U

theorem Data.colour_zero (H:v*w=R.d):R.colour v≠R.colour w:=by
  apply R.colour_distinct
  have T:R.c^(R.coord v+n)=R.c^R.coord w:=by
    rw [pow_add,R.coord_spec,R.coord_spec,R.middle,mul_neg_one,R.opposite H]
  have P:=R.frame.anti (R.coord v) (R.coord_range v).2
  rwa [R.power T,Nat.mod_eq_of_lt (R.coord_range w).2] at P

def Data.tip (u:K):K:=if u=0 then -R.d else R.d

theorem Data.chord (U:u=0 ∨ R.live u) (E:v≠w)
    (H:(w-v)*(R.tip u-v^2)=(w^2-v^2)*(u-v)):R.colour v≠R.colour w:=by
  have G:(v+w)*u-v*w=R.tip u:=by
    apply mul_right_cancel₀ (sub_ne_zero.mpr E.symm)
    linear_combination -H
  rcases U with rfl|U
  · rw [tip,ite_eq_left rfl] at G
    exact R.colour_zero (by linear_combination -G)
  rw [tip,ite_eq_right (R.live_ne U)] at G
  exact R.colour_live U E G

end
end Torus.Duplex.Circle
