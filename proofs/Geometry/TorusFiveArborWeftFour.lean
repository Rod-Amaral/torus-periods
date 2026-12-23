import TorusFiveArborWeftMatch
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.poolPossible (F:Board 3 a (b+1) t)
    (xy:x≠y) (A:F.Inside i x P) (B:F.Inside j y P) (E:F.E (i,x,u)=F.E (j,y,u)) :
    2≤(F.pool x P).card+(F.pool y P).card:=by
  have paired (r:Fin t) (L:F.Inside r x P) (R:F.Inside r y P):
      2≤(F.pool x P).card+(F.pool y P).card:=
    Nat.add_le_add (card_pos.mpr ⟨_,Board.paired_pool xy L R 0⟩)
      (card_pos.mpr ⟨_,Board.paired_pool xy.symm R L 0⟩)
  have I:=Board.inside_iff.mp A
  have J:=Board.inside_iff.mp B
  rcases J.dichotomy (by decide) i with K|K
  · exact paired i A (Board.inside_iff.mpr K)
  rcases I.dichotomy (by decide) j with L|L
  · exact paired j (Board.inside_iff.mpr L) B
  have entry {i j:Fin t} {x y:ZMod 2} (xy:x≠y) (I:F.Here i x b P.val)
      (K:F.Away i y b P.val) (J:F.Here j y b P.val) (L:F.Away j x b P.val)
      (E:F.E (i,x,u)=F.E (j,y,u)) : 0<(F.pool x P).card:=by
    refine card_pos.mpr ⟨F.S (i,x,u),mem_filter.mpr ⟨mem_univ _,⟨i,u,rfl⟩,?_⟩⟩
    intro l v V
    have H:=Board.matchRoom (by decide) xy I K J L E V.symm
    simpa [Board.rootAt] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr H
  exact Nat.add_le_add (entry xy I K J L E) (entry xy.symm J L I K E.symm)

theorem Board.twoTwo (F:Board 3 a (b+1) t) (xy:x≠y)
    (m:2≤(F.rowsAt x P).card) (n:2≤(F.rowsAt y P).card) :
    2≤(F.pool x P).card+(F.pool y P).card:=by
  obtain ⟨i,I,j,J,U⟩:=one_lt_card.mp m
  obtain ⟨k,K,l,L,V⟩:=one_lt_card.mp n
  have X:F.DuoAt i j x P:=⟨U,Board.row_inside m I,Board.row_inside m J⟩
  have Y:F.DuoAt k l y P:=⟨V,Board.row_inside n K,Board.row_inside n L⟩
  obtain ⟨c,A,B⟩:=meet_two _ _ _ _ (X.distinct 0) (Y.distinct 0)
  obtain ⟨g,G⟩:=X.chooseAt A
  obtain ⟨h,H⟩:=Y.chooseAt B
  have R:=X.incl (G 0).1
  have S:=Y.incl (H 0).1
  exact F.poolPossible xy R S (R.join S ((G 0).2.trans (H 0).2.symm))

theorem Board.oneThree (F:Board 3 a (b+1) t) (xy:x≠y) (A:F.Inside i x P)
    (n:3≤(F.rowsAt y P).card) : 2≤(F.pool x P).card+(F.pool y P).card:=by
  obtain ⟨j,J,E⟩:=Board.at_three n (F.stemAt x i 0)
  have B:=Board.row_inside (by omega:2≤(F.rowsAt y P).card) J
  exact F.poolPossible xy A B (A.join B E.symm)

#print axioms Board.twoTwo
#print axioms Board.oneThree

end
end Torus.Duplex.Ridge
