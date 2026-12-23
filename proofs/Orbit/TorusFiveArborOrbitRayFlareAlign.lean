import TorusFiveArborOrbitRayFlareSpread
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


theorem Patch.drag (Z:Patch F x y P i j h n s U) (E:i≠j) (I:u∈U)
    (N:¬F.h (i,x,u) ≡ F.h (j,y,u) [ZMOD (2^d:ℕ)])
    (v:ZMod q):¬F.h (i,y,v) ≡ F.h (j,y,u) [ZMOD (2^d:ℕ)]:=by
  intro L
  have C:F.E (i,y,v)≠F.E (j,y,u):=
    fun G=>E (F.col_inj (by have :=Z.big;omega) y v (G.trans (Z.within u v)))
  have V:¬F.h (i,y,v) ≡ F.h (j,y,u) [ZMOD (q^(b+1):ℕ)]:=
    fun G=>C ((ZMod.intCast_eq_intCast_iff _ _ _).mpr G)
  have D:=(ZMod.intCast_eq_intCast_iff _ _ _).mp (Z.across I u).symm
  have xy:=Z.xy
  exact (F.ok (j,y,u) (i,y,v) (i,x,u) (by simp [Ne.symm E]) (by simp [xy.symm])
    (by simp [xy.symm]) (chase L N) (flip (chase D V))).2.2 rfl

theorem Patch.matching (Z:Patch F x y P i j h n s U) (M:h≤U.card) (K:n<U.card)
    (d:ℕ) (D:d≤a-s) :
    ∀u∈U,F.h (i,x,u) ≡ F.h (j,y,u) [ZMOD (2^d:ℕ)]:=by
  by_cases E:i=j
  · subst j
    exact fun u _=>baseEq D (Z.toCheap.paired u)
  induction d with
  | zero=>intro u _;simp [Int.ModEq]
  | succ d ih=>
    have H:cube (fun v=>F.h (j,y,v)) U (d+1):=by
      intro v J w T
      exact (Z.signal E D (ih (by omega) w T)).symm.trans (Z.signal E D (ih (by omega) v J))
    intro u I
    by_contra G
    apply K.not_ge
    apply Z.cut Subset.rfl M H
    intro w _ v J L
    exact Z.drag E I G w ((baseEq D (Z.toCheap.paired w).symm).trans (L.trans (H u I v J)))

end
end Torus.Duplex.Ridge.Flare
