import TorusFiveSlabPool
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.atRows :
    i∈F.rowsAt x P ↔ F.rootAt x i 0=P:=by simp [Board.rowsAt]

theorem Board.pair_inside (ne:i≠j) (A:i∈F.rowsAt x P) (B:j∈F.rowsAt x P) :
    F.Inside i x P:=by
  have E: F.h (i,x,0) ≡ F.h (j,x,0) [ZMOD (3^b:ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp ((Board.atRows.mp A).trans (Board.atRows.mp B).symm)
  intro w
  have H:=(F.sheet univ x).lock (by decide) (mem_univ i) (mem_univ j) ne E w 0
  exact ((ZMod.intCast_eq_intCast_iff _ _ _).mpr H).trans (Board.atRows.mp B)

theorem Board.row_inside (size:2≤(F.rowsAt x P).card) (A:i∈F.rowsAt x P):
    F.Inside i x P:=by
  obtain ⟨j,J,k,K,N⟩:=one_lt_card.mp size
  by_cases ne:i≠j
  · exact Board.pair_inside ne A J
  exact Board.pair_inside (by rw [not_not.mp ne];exact N : i≠k) A K

theorem Board.Inside.join (A:F.Inside i x P) (B:F.Inside j y P)
    (E:F.stemAt x i u=F.stemAt y j v) : F.E (i,x,u)=F.E (j,y,v):=by
  apply (ZMod.intCast_eq_intCast_iff _ _ (3^(b+1))).mpr
  rw [pow_succ]
  exact advance ((ZMod.intCast_eq_intCast_iff _ _ _).mp ((A u).trans (B v).symm)) E

theorem Board.stem_inj (A:F.Inside i x P) (B:F.Inside j x P)
    (E:F.stemAt x i u=F.stemAt x j u) : i=j:=
  F.col_inj (by decide) x u (A.join B E)

theorem Board.rows_small (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)):
    (F.rowsAt x P).card≤3:=by
  by_cases g:2≤(F.rowsAt x P).card
  · let f:=fun i=>F.stemAt x i 0
    have I:Set.InjOn f ↑(F.rowsAt x P):=fun _ a _ c e=>
      Board.stem_inj (Board.row_inside g a) (Board.row_inside g c) e
    have R:=card_le_univ ((F.rowsAt x P).image f)
    rwa [card_image_of_injOn I,ZMod.card] at R
  omega

theorem Board.three_still (size:3≤(F.rowsAt x P).card) (A:i∈F.rowsAt x P):
    ¬F.Moves i x b:=
  F.crowd (P:=P.val) (by omega) size
    (fun _ e=>Board.inside_iff.mp (Board.row_inside (by omega) e)) A

theorem Board.Inside.cross (A:F.Inside i x P) (M:F.Moves i x b)
    (xy:x≠y) (big:3≤(F.rowsAt y P).card) : F.Inside i y P:=
  Board.inside_iff.mpr (F.crossing (by decide) (by omega) xy
    (Board.inside_iff.mp A) M big
    (fun _ e=>Board.inside_iff.mp (Board.row_inside (by omega) e)))

#print axioms Board.Inside.cross
#print axioms Board.rows_small

end
end Torus.Duplex.Ridge
