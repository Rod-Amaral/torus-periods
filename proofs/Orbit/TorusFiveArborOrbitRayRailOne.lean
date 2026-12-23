import TorusFiveArborOrbitRayRailSheets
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


theorem Routed.mono (R:Routed F x y P i)
    (H:Bond F (marked F x y P i) (runs F x y i) d) (lt:d<a)
    (U:runs F x y i u) (J:j∈marked F x y P i):
    F.bit d j u=F.bit d i u:=by
  by_cases E:i=j
  · rw [E]
  obtain ⟨v,V,B⟩:=(mem_filter.mp J).2.resolve_left (Ne.symm E)
  exact (R.constant H lt U V J E).trans ((R.align H lt V J E B).symm.trans (R.flat H lt V U))

theorem Routed.sync (R:Routed F x y P i) (d:ℕ) (D:d≤a):
    Bond F (marked F x y P i) (runs F x y i) d:=by
  induction d with
  | zero=>intro k _ _ l _ _;simp [Int.ModEq]
  | succ d ih=>
    have H:=ih (by omega)
    intro k K U l M V
    rw [pow_succ]
    apply advance (H k K U l M V)
    rw [H.matching R.many D k K U,H.matching R.many D l M V,R.mono H D U K,R.mono H D V M]
    exact R.flat H D U V

theorem Routed.impossible (R:Routed F x y P i):False:=by
  obtain ⟨u,_,U,_,_⟩:=R.diverse
  obtain ⟨j,J,N,_⟩:=R.match_row U
  have E:=(R.sync a le_rfl) (i,x,u) R.home U (j,x,u) J U
  exact N (F.bin_inj R.xy u ((ZMod.intCast_eq_intCast_iff _ _ _).mpr E))

theorem Single.unique_move (S:Single F x y P i)
    (U:tail F x i u≠tail F y i 0) (V:tail F x i v≠tail F y i 0):
    tail F x i u=tail F x i v:=by
  by_contra N
  exact Routed.impossible (F:=F) (P:=P) (x:=x) (y:=y) (i:=i) ⟨S,u,v,U,V,N⟩

theorem Single.two_slots (S:Single F x y P i):
    ∃j∈live F y P,i≠j ∧
      ∀u,tail F x i u=tail F y i 0 ∨ tail F x i u=tail F y j 0:=by
  obtain ⟨u,U⟩:=S.other_side
  obtain ⟨j,J,E⟩:=S.slot (tail F x i u)
  refine ⟨j,J,fun h=>U (h ▸ E.symm),fun v=>?_⟩
  exact or_iff_not_imp_left.mpr (fun V=>(S.unique_move V U).trans E.symm)


end
end Torus.Duplex.Ridge.Peel
