import TorusFiveArborOrbitRayDelta
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}


abbrev Stream (R:Type):=ℕ→ℕ→R

def fstStep : Module.End R (Stream R) where
  toFun f a b := f (a+1) b
  map_add' _ _ :=rfl
  map_smul' _ _ :=rfl

def sndStep : Module.End R (Stream R) where
  toFun f a b := f a (b+1)
  map_add' _ _ :=rfl
  map_smul' _ _ :=rfl

theorem powers (f:Stream R) (n a b:ℕ):
    ((fstStep:Module.End R (Stream R))^n) f a b=f (a+n) b ∧
    ((sndStep:Module.End R (Stream R))^n) f a b=f a (b+n) ∧
    (((sndStep-fstStep):Module.End R (Stream R))^n) f a b=delta f n a b:=by
  induction n generalizing a b with
  | zero=>exact ⟨rfl,rfl,rfl⟩
  | succ n ih=>
    rw [pow_succ',pow_succ',pow_succ']
    change ((fstStep:Module.End R (Stream R))^n) f (a+1) b=_ ∧ ((sndStep:Module.End R (Stream R))^n) f a (b+1)=_ ∧
      (((sndStep-fstStep):Module.End R (Stream R))^n) f a (b+1)-
      (((sndStep-fstStep):Module.End R (Stream R))^n) f (a+1) b=_
    rw [(ih _ _).1,(ih _ _).2.1,(ih _ _).2.2,(ih _ _).2.2]
    simp only [delta_step,add_right_comm a 1,add_right_comm b 1,←add_assoc,and_self]

theorem Follows.symm [Nontrivial R] [Fact p.Prime] [CharP R p] (H:Follows s c w)
    (Z:∀a<s,∀b<s,delta (fun u v=>w u*w v) d a b=0) (K:d≤p) (a:ℕ):
    w 0*w (a+p)=w p*w a:=by
  have P:=H.diagonal Z K
  let f:Stream R:=fun i j=>w i*w j
  have B:=powers f p 0 a
  have Q:Commute (sndStep:Module.End R (Stream R)) fstStep:=by
    show sndStep*fstStep=(fstStep:Module.End R (Stream R))*sndStep
    rfl
  have E:=B.2.2
  have : CharP (Module.End R (Stream R)) p:=by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out:p.Prime)).mpr
    rw [←map_natCast (algebraMap R (Module.End R (Stream R))),CharP.cast_eq_zero,map_zero]
  rw [sub_pow_char_of_commute p Q,LinearMap.sub_apply,Pi.sub_apply,Pi.sub_apply,
    B.2.1,B.1,zero_add] at E
  apply sub_eq_zero.mp
  exact E.trans (congrFun (congrFun P 0) a)

end
end Torus.OrbitRay
