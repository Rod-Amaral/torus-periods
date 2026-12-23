import TorusFiveArborOrbitRayShedClose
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


theorem Fork.outside (_R:Fork F x y P i d s)
    (U:u∈regular (row F i x y d s) (F.ordinate (i,y))):
    F.bit d i u≠s:=by
  intro H
  exact mem_regular.mp U (by simp [row,side,H])

theorem Fork.left (R:Fork F x y P i d s)
    (U:u∈regular (row F i x y d s) (F.ordinate (i,y))):
    F.E (i,x,u)=F.E (i,y,0):=by
  simpa only [side,ite_eq_right (R.outside U)] using R.same u

theorem Fork.clean (R:Fork F x y P i d s):
    LocalClear 2 a (row F i x y d s) (F.ordinate (i,y)) (F.proj (i,x)) (F.proj (i,y)):=by
  refine ⟨fun _ _=>rfl,?_⟩
  intro u U v V w _ ne E L
  have xy:=R.xy
  have K:=Weighted.near R.other R.other (R.toSingle.calm R.toSingle.mem w 0)
  apply forbid (i:=pos (i,x) u) (j:=pos (i,x) v) (k:=pos (i,y) w)
    (by simp [pos,ne]) (by simp [pos,xy]) (by simp [pos,xy]) (Or.inl rfl)
    L ((R.left V).trans (R.left U).symm) (K.trans (R.left U).symm)
  rw [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  simpa only [row,side,Parabola.pt,ite_eq_right (R.outside U),ite_eq_right (R.outside V)] using E

theorem Fork.reverse (R:Fork F x y P i d s):
    LocalClear 2 a (F.ordinate (i,y)) (row F i x y d s) (F.proj (i,y)) (F.proj (i,x)):=by
  refine ⟨fun _ _=>rfl,?_⟩
  intro u _ v _ w W ne E L
  have xy:=R.xy
  rw [symm_regular] at W
  have K (u):F.E (i,y,u)=F.E (i,y,0):=
    Weighted.near R.other R.other (R.toSingle.calm R.toSingle.mem u 0)
  apply forbid (i:=pos (i,y) u) (j:=pos (i,y) v) (k:=pos (i,x) w)
    (by simp [pos,ne]) (by simp [pos,xy.symm]) (by simp [pos,xy.symm]) (Or.inl rfl)
    L ((K v).trans (K u).symm) ((R.left W).trans (K u).symm)
  rw [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  simpa only [row,side,Parabola.pt,ite_eq_right (R.outside W)] using E

theorem Fork.all (R:Fork F x y P i d s):
    row F i x y d s=F.ordinate (i,y):=by
  have E:F.Solid (i,y):=fun w=>
    Weighted.near R.other R.other (R.toSingle.calm R.toSingle.mem w 0)
  exact coincide_regular Nat.prime_two (Ink.sufficient R.big) R.graph (arc E) R.clean R.reverse

end
end Torus.Duplex.Ridge.Peel
