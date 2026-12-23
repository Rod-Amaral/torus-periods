import TorusFiveArborOrbitRayHaloLevel
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


theorem Cluster.within (Z:Cluster F x y P i j R h n s U) (v w:ZMod q):
    F.E (j,y,v)=F.E (j,y,w):=
  Weighted.near (Z.toSingle.right Z.member) (Z.toSingle.right Z.member)
    (Z.toSingle.calm Z.member v w)

theorem Cluster.across (Z:Cluster F x y P i j R h n s U) (I:u∈U) (w:ZMod q):
    F.E (j,y,w)=F.E (i,x,u):=
  Weighted.near (Z.toSingle.right Z.member) Z.here
    ((Z.toSingle.calm Z.member w 0).trans (Z.hit u I).symm)

theorem Cluster.inside (Z:Cluster F x y P i j R h n s U) (I:u∈U) (J:v∈U):
    F.E (i,x,v)=F.E (i,x,u):=(Z.across J 0).symm.trans (Z.across I 0)

theorem Cluster.sharp (Z:Cluster F x y P i j R h n s U):
    Unbent (F.ordinate (i,x)) U:=by
  intro u I v J w K a b c B
  apply forbid (i:=pos (i,x) u) (j:=pos (i,x) v) (k:=pos (i,x) w)
    (by simp [pos,a]) (by simp [pos,b]) (by simp [pos,c]) (Or.inl rfl)
    (vertical x _ _ _) (Z.inside I J) (Z.inside I K)
  rwa [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]

theorem Cluster.different (Z:Cluster F x y P i j R h n s U) (I:u∈U):
    F.ordinate (i,x) u≠F.ordinate (j,y) u:=by
  intro G
  let V:=U.filter (fun v=>F.S (i,x,v)=F.S (i,x,u))
  have C:1<V.card:=Z.gain.basic.trans (Z.many u I)
  obtain ⟨v,J,N⟩:=exists_mem_ne C u
  obtain ⟨K,E⟩:=mem_filter.mp J
  have xy:=Z.xy
  apply forbid (i:=pos (i,x) u) (j:=pos (i,x) v) (k:=pos (j,y) u)
    (by simp [pos,N.symm]) (by simp [pos,xy]) (by simp [pos,xy]) (Or.inl rfl)
    (Fair.twin E.symm) (Z.inside I K) (Z.across I u)
  rw [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]
  simp [Parabola.pt,det,G]

end
end Torus.Duplex.Ridge.Halo
