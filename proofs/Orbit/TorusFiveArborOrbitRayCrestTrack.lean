import TorusFiveArborOrbitRayCrest
namespace Torus.Duplex.Ridge.Crest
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


variable {g:Pick t q}

theorem pointwise (A:Track F P i j g c) (big:17≤q) (xy:x≠y) (u:ZMod q):
    ((F.h (g x u,x,u):ℤ):ZMod (q^(b+2)))=F.h (g y u,y,u):=by
  have B:=clear (P:=(0,x)) (Q:=(0,y)) xy (A.fixed x) (A.fixed y) (A.copy x y 0 0)
  have C:=clear (P:=(0,y)) (Q:=(0,x)) xy.symm (A.fixed y) (A.fixed x) (A.copy y x 0 0)
  have E:=Duo.coincide Nat.prime_two (Ink.sufficient big) (arc (A.fixed x))
    (arc (A.fixed y)) B C
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  rw [pow_succ]
  exact advance ((ZMod.intCast_eq_intCast_iff _ _ _).mp (A.copy x y u u)) (congrFun E u)

theorem Pair.full_match (S:Pair F x y P i j) (H:k=i ∨ k=j) (I:l=i ∨ l=j)
    (E:tail F x k u=tail F y l 0):
    ((F.h (k,x,u):ℤ):ZMod (q^(b+2)))=F.h (l,y,u):=by
  obtain ⟨g,G⟩:=S.trace I
  have U:g x u=k:=F.col_inj S.odd x u (Weighted.near (G.rooted x u x) (S.here H)
    ((G.matchAt x u).trans E.symm))
  have V:g y u=l:=F.col_inj S.odd y u (Weighted.near (G.rooted y u y) (S.other I)
    ((G.matchAt y u).trans (S.same I u 0).symm))
  have C:=pointwise G (by have :=S.big;omega) S.xy u
  rwa [U,V] at C

end
end Torus.Duplex.Ridge.Crest
