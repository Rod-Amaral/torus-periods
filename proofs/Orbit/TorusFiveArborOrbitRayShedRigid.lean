import TorusFiveArborOrbitRayShedGraph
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


def splitOff (F:Board q a (b+1) t) (i:Fin t) (d:ℕ) (s:ZMod 2):=
  univ.filter (fun u=>F.bit d i u≠s)

def leftOver (F:Board q a (b+1) t) (i:Fin t) (d:ℕ) (s:ZMod 2):=
  univ.filter (fun u=>F.bit d i u=s)

theorem sizes (F:Board q a (b+1) t) (i:Fin t) (d:ℕ) (s:ZMod 2):
    (splitOff F i d s).card+(leftOver F i d s).card=q:=by
  rw [add_comm]
  unfold splitOff leftOver
  simpa only [ne_eq,card_univ,ZMod.card] using card_filter_add_card_filter_not
    (s:=(univ:Finset (ZMod q))) (fun u=>F.bit d i u=s)

theorem Fork.rigid (R:Fork F x y P i d s) (H:(splitOff F i d s).card+2<q):
    row F i x y d s=F.ordinate (i,y):=by
  have E:F.Solid (i,y):=fun w=>
    Weighted.near R.other R.other (R.toSingle.calm R.toSingle.mem w 0)
  obtain ⟨_,A⟩:=Mirror.Spin.chart (by have :=R.big;omega:2<q) R.graph (arc E)
  by_contra Z
  have U:regular (row F i x y d s) (F.ordinate (i,y)) ⊆splitOff F i d s:=by
    intro u J
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro G
    exact (mem_regular.mp J) (by simp [row,side,G])
  exact H.not_ge ((A.size Z).trans (Nat.add_le_add_right (card_le_card U) _))

theorem Fork.different (R:Fork F x y P i d s) (H:(splitOff F i d s).card+2<q)
    (U:u∈splitOff F i d s) (V:v∈splitOff F i d s) (E:F.S (i,x,u)=F.S (i,x,v)):
    u=v:=by
  have X:F.bit d i u≠s:=(mem_filter.mp U).2
  have Y:F.bit d i v≠s:=(mem_filter.mp V).2
  have G:=congrFun (R.rigid H) u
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

end
end Torus.Duplex.Ridge.Peel
