import TorusFiveArborOrbitRayFlare
namespace Torus.Duplex.Ridge.Flare
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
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


structure Patch (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i j:Fin t) (h n s:ℕ) (U:Finset (ZMod q)):Prop extends Cheap F x y P i h n s where
  member:j∈live F y P
  hit:∀u∈U,tail F x i u=tail F y j 0
  different:∀u∈U,F.ordinate (i,x) u≠F.ordinate (j,y) u

theorem Patch.within (Z:Patch F x y P i j h n s U) (v w:ZMod q):
    F.E (j,y,v)=F.E (j,y,w):=
  Weighted.near (Z.toSingle.right Z.member) (Z.toSingle.right Z.member)
    (Z.toSingle.calm Z.member v w)

theorem Patch.across (Z:Patch F x y P i j h n s U) (I:u∈U) (w:ZMod q):
    F.E (j,y,w)=F.E (i,x,u):=
  Weighted.near (Z.toSingle.right Z.member) Z.here
    ((Z.toSingle.calm Z.member w 0).trans (Z.hit u I).symm)

theorem Patch.inside (Z:Patch F x y P i j h n s U) (I:u∈U) (J:v∈U):
    F.E (i,x,v)=F.E (i,x,u):=(Z.across J 0).symm.trans (Z.across I 0)

theorem Patch.sharp (Z:Patch F x y P i j h n s U):
    Unbent (F.ordinate (i,x)) U:=by
  intro u I v J w K a b c B
  apply forbid (i:=pos (i,x) u) (j:=pos (i,x) v) (k:=pos (i,x) w)
    (by simp [pos,a]) (by simp [pos,b]) (by simp [pos,c]) (Or.inl rfl)
    (vertical x _ _ _) (Z.inside I J) (Z.inside I K)
  rwa [plane_det (Fact.out:q.Prime),point_eq,point_eq,point_eq]

theorem Patch.signal (Z:Patch F x y P i j h n s U) (E:i≠j) (D:d<a-s)
    (H:F.h (i,x,u) ≡ F.h (j,y,u) [ZMOD (2^d:ℕ)]):
    F.h (j,x,0) ≡ F.h (j,y,u) [ZMOD (2^(d+1):ℕ)]:=by
  have C:=Z.toSingle.right Z.member
  have N:¬F.h (j,x,0) ≡ F.h (j,y,u) [ZMOD (q^b:ℕ)]:=
    fun L=>Z.toSingle.out E 0 (L.trans (C u))
  have A:=(Z.toCheap.paired u).symm
  have W (e:ℕ) (T:F.h (i,y,u) ≡ F.h (j,y,u) [ZMOD (2^e:ℕ)]):
      F.h (j,x,0) ≡ F.h (j,y,u) [ZMOD (2^e:ℕ)]:=by
    by_contra G
    have xy:=Z.xy
    exact (F.ok (j,y,u) (i,y,u) (j,x,0) (by simp [Ne.symm E]) (by simp [xy.symm])
      (by simp [E]) (chase T G) (chase ((Z.other u).trans (C u).symm) N)).2.1 rfl
  have L:=W d ((baseEq D.le A).trans H)
  by_contra M
  have B:¬F.h (i,x,u) ≡ F.h (j,y,u) [ZMOD (2^(d+1):ℕ)]:=
    fun G=>M (W _ ((baseEq D A).trans G))
  have xy:=Z.xy
  have K:=match_three H L B M
  exact (F.ok (i,x,u) (j,x,0) (j,y,u) (by simp [E]) (by simp [E]) (by simp [xy])
    (chase K.symm (fun e=>B e.symm))
    (flip (chase ((C u).trans (Z.here u).symm)
      (fun e=>N (e.trans ((Z.here u).trans (C u).symm)))))).2.2 rfl

end
end Torus.Duplex.Ridge.Flare
