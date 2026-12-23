import TorusFiveArborOrbitRayRailRoute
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


theorem Routed.stay (R:Routed F x y P i) (z:ZMod 2):F.Here i z b P.val:=by
  rcases (by decide:∀x y z:ZMod 2,x≠y→z=x ∨ z=y) x y z R.xy with rfl|rfl
  · exact R.here
  exact R.other

theorem Routed.align (R:Routed F x y P i)
    (H:Bond F (marked F x y P i) (runs F x y i) d) (lt:d<a)
    (U:runs F x y i u) (J:j∈marked F x y P i)
    (A:i≠j) (E:tail F x i u=tail F y j 0):
    F.bit d i u=F.bit d j u:=by
  apply (switch x y _ _ R.xy).mp
  intro L
  obtain ⟨v,V,N⟩:=R.choose_other u
  let z:=x-F.bit d i u+F.bit d i v
  have K:=H.section R.many lt (i,x,u) (j,y,u) (i,z,v) R.home J R.home U U V L
    (by simp [Board.tag,z])
  have M:tail F x i u≠tail F z i v:=by
    rcases (by decide:∀x y z:ZMod 2,x≠y→z=x ∨ z=y) x y z R.xy with T|T
    · rw [T];exact N
    rw [T,R.toSingle.calm R.toSingle.mem v 0];exact U
  have G:¬F.h (i,z,v) ≡ F.h (i,x,u) [ZMOD (q^(b+1):ℕ)]:=
    fun e=>M ((digitEq (Fact.out:q.Prime).pos (Nat.lt_succ_self b) e).symm)
  have D:=R.toSingle.right (mem_filter.mp J).1
  have C:tail F y j u=tail F x i u:=(R.toSingle.calm (mem_filter.mp J).1 u 0).trans E.symm
  have W:=(ZMod.intCast_eq_intCast_iff _ _ _).mp (Weighted.near D R.here C)
  have ne:u≠v:=fun e=>N (by rw [e])
  exact (F.ok (i,x,u) (j,y,u) (i,z,v) (by simp [A]) (by simp [ne]) (by simp [ne]) K
    (chase W G)).2.1 rfl


end
end Torus.Duplex.Ridge.Peel
