import TorusFiveArborOrbitRayShedClear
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

theorem Fork.injective (R:Fork F x y P i d s)
    (U:u∈splitOff F i d s) (V:v∈splitOff F i d s) (E:F.S (i,x,u)=F.S (i,x,v)):
    u=v:=by
  have X:F.bit d i u≠s:=(mem_filter.mp U).2
  have Y:F.bit d i v≠s:=(mem_filter.mp V).2
  have G:=congrFun R.all u
  change row F i x y d s u=F.ordinate (i,y) u at G
  simp only [row,side,ite_eq_right X] at G
  have I:=R.same u
  have J:=R.same v
  simp only [side,ite_eq_right X,ite_eq_right Y] at I J
  have K:=Weighted.near R.other R.other (R.toSingle.calm R.toSingle.mem u 0)
  by_contra N
  have xy:=R.xy
  apply forbid (i:=pos (i,x) u) (j:=pos (i,x) v) (k:=pos (i,y) u)
    (by simp [pos,N]) (by simp [pos,xy]) (by simp [pos,xy]) (Or.inl rfl)
    (Fair.twin E) (J.trans I.symm) (K.trans I.symm)
  rw [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  simp [Parabola.pt,det,G]
theorem Fork.cost_full (R:Fork F x y P i d s):
    (splitOff F i d s).card+1≤(pool F x P).card:=by
  obtain ⟨v,V⟩:=R.toSingle.other_side
  have W:=R.moved v V
  let f:ZMod q→ZMod (2^a):=fun u=>F.S (i,x,u)
  have I:Set.InjOn f (↑(splitOff F i d s)):=fun _ U _ J e=>R.injective U J e
  have J:f v∉(splitOff F i d s).image f:=by
    intro N
    obtain ⟨u,U,E⟩:=mem_image.mp N
    exact (mem_filter.mp U).2 ((R.shared E).trans W)
  rw [←card_image_of_injOn I,←card_insert_of_notMem J]
  apply card_le_card
  intro r G
  rcases mem_insert.mp G with rfl|K
  · exact R.toSingle.protected v
  obtain ⟨u,_,rfl⟩:=mem_image.mp K
  exact R.toSingle.protected u

end
end Torus.Duplex.Ridge.Peel
