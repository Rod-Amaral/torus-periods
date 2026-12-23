import TorusFiveArborOrbitRayRail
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


def runs (F:Board q a (b+1) t) (x y:ZMod 2) (i:Fin t) (u:ZMod q):Prop:=
  tail F x i u≠tail F y i 0

def marked (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b)) (i:Fin t):Finset (Fin t):=
  (live F y P).filter (fun j=>j= i ∨ ∃u,runs F x y i u ∧ tail F x i u=tail F y j 0)

structure Routed (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b))
    (i:Fin t):Prop extends Single F x y P i where
  diverse:∃u v,runs F x y i u ∧ runs F x y i v ∧ tail F x i u≠tail F x i v

theorem Routed.home (R:Routed F x y P i):i∈marked F x y P i:=
  mem_filter.mpr ⟨R.toSingle.mem,.inl rfl⟩

theorem Routed.match_row (R:Routed F x y P i) (U:runs F x y i u):
    ∃j∈marked F x y P i,i≠j ∧ tail F x i u=tail F y j 0:=by
  obtain ⟨j,J,E⟩:=R.toSingle.slot (tail F x i u)
  exact ⟨j,mem_filter.mpr ⟨J,.inr ⟨u,U,E.symm⟩⟩,fun h=>U (h ▸ E.symm),E.symm⟩

theorem Routed.many (R:Routed F x y P i):3≤(marked F x y P i).card:=by
  obtain ⟨u,v,U,V,N⟩:=R.diverse
  obtain ⟨j,J,A,B⟩:=R.match_row U
  obtain ⟨k,K,C,D⟩:=R.match_row V
  have E:j≠k:=fun h=>N (by rw [B,D,h])
  have W:({i,j,k}:Finset (Fin t))⊆marked F x y P i:=by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨R.home,J,K⟩
  have H:=card_le_card W
  simpa [A,C,E] using H

theorem Routed.choose_other (R:Routed F x y P i) (u:ZMod q):
    ∃v,runs F x y i v ∧ tail F x i u≠tail F x i v:=by
  obtain ⟨v,w,V,W,N⟩:=R.diverse
  by_cases E:tail F x i u=tail F x i v
  · exact ⟨w,W,E.symm ▸ N⟩
  exact ⟨v,V,E⟩


end
end Torus.Duplex.Ridge.Peel
