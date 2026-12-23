import TorusFiveArborOrbitRayRailSteady
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

variable {z:ZMod 2}


theorem Routed.intercept (R:Routed F x y P i)
    (U:runs F x y i u) (V:runs F x y i v) (N:tail F x i u≠tail F x i v):
    ∃w c,runs F x y i w ∧
      v-u=(tail F x i v-tail F x i u)*c ∧
      w-u=(tail F y i 0-tail F x i u)*c:=by
  let c:=(v-u)/(tail F x i v-tail F x i u)
  let w:=u+(tail F y i 0-tail F x i u)*c
  have B:v-u=(tail F x i v-tail F x i u)*c:=by
    unfold c
    field_simp [sub_ne_zero.mpr (Ne.symm N)]
  have C:w-u=(tail F y i 0-tail F x i u)*c:=add_sub_cancel_left _ _
  refine ⟨w,c,?_,B,C⟩
  intro E
  have G:Line q (q^(b+1+1)) (loc u (F.h (i,x,u))) (loc v (F.h (i,x,v)))
      (loc w (F.h (i,x,w))):=by
    apply Fair.ray (c:=c) ((R.here v).trans (R.here u).symm)
      ((R.here w).trans (R.here u).symm) B
    change w-u=(tail F x i w-tail F x i u)*c
    rwa [E]
  have uv:u≠v:=fun e=>N (by rw [e])
  have uw:u≠w:=fun e=>U (by rw [e,E])
  have vw:v≠w:=fun e=>V (by rw [e,E])
  exact (F.ok (i,x,u) (i,x,v) (i,x,w) (by simp [uv]) (by simp [uw]) (by simp [vw])
    (vertical x _ _ _) G).1 rfl


end
end Torus.Duplex.Ridge.Peel
