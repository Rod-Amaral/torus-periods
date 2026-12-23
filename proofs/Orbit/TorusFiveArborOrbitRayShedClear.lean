import TorusFiveArborOrbitRayShedWhole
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

open Mirror.Spin Strips
variable {S:Finset (ZMod q)} {A B:ZMod q→ZMod q} {s:ZMod 2}


theorem Single.static (S:Single F x y P i) (E:tail F x i u=tail F y i 0)
    (J:F.S (j,y,v)=F.S (i,y,u)):j=i:=by
  by_contra Z
  have B:F.E (i,x,u)=F.E (i,y,u):=
    Weighted.near S.here S.other (E.trans (S.calm S.mem u 0).symm)
  have C:F.E (j,y,v)≠F.E (i,y,u):=fun h=>Z (F.col_inj (by have :=S.big;omega) y v
    (h.trans (Weighted.near S.other S.other (S.calm S.mem u v))))
  have U:=(ZMod.intCast_eq_intCast_iff _ _ _).mp B
  have V:¬F.h (j,y,v) ≡ F.h (i,y,u) [ZMOD (q^(b+1):ℕ)]:=
    fun h=>C ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
  have xy:=S.xy
  exact (F.ok (i,y,u) (i,x,u) (j,y,v) (by simp [xy.symm]) (by simp [Ne.symm Z]) (by simp [xy])
    (Fair.turned J.symm) (chase U V)).1 rfl

theorem Fork.stationary (R:Fork F x y P i d s) (U:u∈splitOff F i d s):
    tail F x i u=tail F y i 0:=by
  by_contra V;exact (mem_filter.mp U).2 (R.moved u V)

theorem Fork.unshared (R:Fork F x y P i d s) (U:u∈splitOff F i d s)
    (E:F.S (i,y,u)=F.S (i,y,v)):u=v:=by
  have X:F.bit d i u≠s:=(mem_filter.mp U).2
  have G:=congrFun R.all u
  change row F i x y d s u=F.ordinate (i,y) u at G
  simp only [row,side,ite_eq_right X] at G
  have I:=Weighted.near R.here R.other
    ((R.stationary U).trans (R.toSingle.calm R.toSingle.mem u 0).symm)
  have K:=Weighted.near R.other R.other (R.toSingle.calm R.toSingle.mem v u)
  by_contra N
  have xy:=R.xy
  apply forbid (i:=pos (i,y) u) (j:=pos (i,y) v) (k:=pos (i,x) u)
    (by simp [pos,N]) (by simp [pos,xy.symm]) (by simp [pos,xy.symm]) (Or.inl rfl)
    (Fair.twin E) K I
  rw [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  simp [Parabola.pt,det,G]

end
end Torus.Duplex.Ridge.Peel
