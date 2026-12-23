import TorusFiveArborOrbitRayRailAlign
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


theorem Routed.constant (R:Routed F x y P i)
    (H:Bond F (marked F x y P i) (runs F x y i) d) (lt:d<a)
    (U:runs F x y i u) (V:runs F x y i v) (J:j∈marked F x y P i) (A:i≠j):
    F.bit d j u=F.bit d j v:=by
  apply (switch y x _ _ R.xy.symm).mp
  intro L
  let z:=y-F.bit d j u+F.bit d i u
  have K:=H.section R.many lt (j,y,u) (i,z,u) (j,x,v) J R.home J U U V
    (by simp [Board.tag,z]) L
  have D:=R.toSingle.right (mem_filter.mp J).1
  have W:=((R.stay z) u).trans (D u).symm
  have G:¬F.h (j,x,v) ≡ F.h (j,y,u) [ZMOD (q^b:ℕ)]:=
    fun e=>R.toSingle.out A v (e.trans (D u))
  have xy:=R.xy
  exact (F.ok (j,y,u) (i,z,u) (j,x,v) (by simp [Ne.symm A]) (by simp [Ne.symm xy])
    (by simp [A]) K (chase W G)).2.1 rfl

theorem Routed.same (R:Routed F x y P i)
    (H:Bond F (marked F x y P i) (runs F x y i) d) (lt:d<a)
    (U:runs F x y i u) (V:runs F x y i v)
    (E:tail F x i u=tail F x i v):F.bit d i u=F.bit d i v:=by
  obtain ⟨j,J,A,B⟩:=R.match_row U
  rw [R.align H lt U J A B,R.align H lt V J A (E.symm.trans B)]
  exact R.constant H lt U V J A


end
end Torus.Duplex.Ridge.Peel
