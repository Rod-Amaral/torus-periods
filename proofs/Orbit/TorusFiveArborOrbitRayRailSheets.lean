import TorusFiveArborOrbitRayRailIntercept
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


theorem Routed.sheets (R:Routed F x y P i)
    (H:Bond F (marked F x y P i) (runs F x y i) d) (lt:d<a)
    (U:runs F x y i u) (V:runs F x y i v) (W:runs F x y i w)
    (B:v-u=(tail F x i v-tail F x i u)*c)
    (C:w-u=(tail F y i 0-tail F x i u)*c)
    (E:F.bit d i v=F.bit d i w):F.bit d i u=F.bit d i w:=by
  obtain ⟨j,J,A,D⟩:=R.match_row V
  have P₁:=R.toSingle.right (mem_filter.mp J).1
  have G:Line q (q^(b+1+1)) (loc u (F.h (i,x,u))) (loc v (F.h (j,y,v)))
      (loc w (F.h (i,y,w))):=by
    apply Fair.ray (c:=c) ((P₁ v).trans (R.here u).symm)
      ((R.other w).trans (R.here u).symm)
    · change v-u=(tail F y j v-tail F x i u)*c
      rwa [R.toSingle.calm (mem_filter.mp J).1 v 0,←D]
    change w-u=(tail F y i w-tail F x i u)*c
    rwa [R.toSingle.calm R.toSingle.mem w 0]
  apply (switch x y _ _ R.xy).mp
  intro L
  have M:F.bit d j v=F.bit d i w:=(R.align H lt V J A D).symm.trans E
  have N:=H.section R.many lt (i,x,u) (j,y,v) (i,y,w) R.home J R.home U V W
    (by change _=y-F.bit d j v;rwa [M]) L
  have xy:=R.xy
  exact (F.ok (i,x,u) (j,y,v) (i,y,w) (by simp [A]) (by simp [xy])
    (by simp [Ne.symm A]) N G).2.1 rfl

theorem Routed.flat (R:Routed F x y P i)
    (H:Bond F (marked F x y P i) (runs F x y i) d) (lt:d<a)
    (U:runs F x y i u) (V:runs F x y i v):F.bit d i u=F.bit d i v:=by
  by_cases N:tail F x i u=tail F x i v
  · exact R.same H lt U V N
  obtain ⟨w,c,W,B,C⟩:=R.intercept U V N
  by_contra E
  rcases (by decide:∀r s t:ZMod 2,r ≠ s → r = t ∨ s = t) _ _ (F.bit d i w) E with G|G
  · have L:=R.sheets H lt V U W (c:=c) (by linear_combination -B)
      (by linear_combination C-B) G
    exact E (G.trans L.symm)
  exact E ((R.sheets H lt U V W B C G).trans G.symm)


end
end Torus.Duplex.Ridge.Peel
