import TorusFiveArborOrbitRayDuetStronger
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]

def root (F:Board q a (b+1) t) (x:ZMod 2) (i:Fin t):ZMod (q^b):=F.h (i,x,0)

def tail (F:Board q a (b+1) t) (x:ZMod 2) (i:Fin t) (u:ZMod q):ZMod q:=
  dig q (q^b) (F.h (i,x,u))

def live (F:Board q a (b+1) t) (x:ZMod 2) (P:ZMod (q^b)):Finset (Fin t):=
  univ.filter (fun i=>root F x i=P)

theorem present : i∈live F x P ↔ F.h (i,x,0) ≡ P.val [ZMOD (q^b:ℕ)]:=by
  rw [live,Finset.mem_filter,root,←ZMod.intCast_eq_intCast_iff,
    Int.cast_natCast,ZMod.natCast_zmod_val]
  exact and_iff_right (mem_univ _)

theorem tally (F:Board q a (b+1) t) (x:ZMod 2):∑P,(live F x P).card=t:=by
  simpa [live] using sum_card_fiberwise_eq_card_filter
     (univ:Finset (Fin t)) (univ:Finset (ZMod (q^b))) (root F x)

omit [Fact q.Prime] in
theorem near (A:F.Here i x b P.val) (B:F.Here j y b P.val)
    (E:tail F x i u=tail F y j v):F.E (i,x,u)=F.E (j,y,v):=by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  rw [pow_succ]
  exact advance ((A u).trans (B v).symm) E

theorem unique (odd:2<q) (I:i∈live F x P) (J:j∈live F x P)
    (E:tail F x i 0=tail F x j 0):i=j:=by
  apply F.col_inj odd x 0
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  rw [pow_succ]
  exact advance ((present.mp I).trans (present.mp J).symm) E

theorem limit (odd:2<q):(live F x P).card≤q:=by
  let f:Fin t→ZMod q:=fun i=>tail F x i 0
  have H:Set.InjOn f (↑(live F x P)):=fun _ hi _ hj e=>unique odd hi hj e
  have G:=card_le_univ ((live F x P).image f)
  rwa [card_image_of_injOn H,ZMod.card] at G

theorem joined (odd:2<q) (big:2≤(live F x P).card)
    (I:i∈live F x P):F.Here i x b P.val:=by
  obtain ⟨j,J,ne⟩:=exists_mem_ne (by omega:1<(live F x P).card) i
  have L:=(F.sheet univ x).lock odd (mem_univ i) (mem_univ j) ne.symm
    ((present.mp I).trans (present.mp J).symm)
  exact fun u=>(L u 0).trans (present.mp J)

end
end Torus.Duplex.Ridge.Weighted
