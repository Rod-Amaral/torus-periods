import TorusFiveArborOrbitRayGaleFirst
namespace Torus.Duplex.Ridge.Gale
open Halo (price)
open Flare
open Halo (block in_block)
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


theorem Common.second (C:Common F x y P i j d)
    (U:u∈sound F x y i j) (V:v∈sound F x y i j):
    raw F d i y u=raw F d j x v:=by
  apply (switch y x _ _ C.xy.symm).mp
  intro L
  change tag F d i y u=tag F d j x v at L
  have B:¬F.h (j,x,v) ≡ F.h (i,y,u) [ZMOD (q^b:ℕ)]:=
    fun e=>C.toSingle.out C.ne v (e.trans (C.other u))
  have ij:=C.ne
  have xy:=C.xy
  have E:tag F d i x u≠tag F d j y u:=(switch x y _ _ xy).mpr (C.first U)
  by_cases H:tag F d i y u=tag F d i x u
  · have R:=C.query (.inl rfl) (.inl rfl) (.inr rfl) U U V H L
    exact (F.ok (i,y,u) (i,x,u) (j,x,v) (by simp [xy.symm]) (by simp [ij])
      (by simp [ij]) R (chase ((C.here u).trans (C.other u).symm) B)).1 rfl
  have H':tag F d i y u=tag F d j y u:=
    (by decide:∀r s t:ZMod 2,r≠s → t≠r → t=s) _ _ _ E H
  have R:=C.query (.inl rfl) (.inr rfl) (.inr rfl) U U V H' L
  exact (F.ok (i,y,u) (j,y,u) (j,x,v) (by simp [ij]) (by simp [ij])
    (by simp [xy.symm]) R (chase ((C.toSingle.right C.mem u).trans (C.other u).symm) B)).2.2 rfl

theorem Common.constant (C:Common F x y P i j d)
    (U:u∈sound F x y i j) (V:v∈sound F x y i j):
    raw F d i y u=raw F d i y v:=(C.second U V).trans (C.second V V).symm

end
end Torus.Duplex.Ridge.Gale
