import TorusFiveArborWeftCharge
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.in_room (F:Board 3 a (b+1) t)
    (I:i∈F.rowsAt x P) (J:j∈F.rowsAt y P)
    (a:¬F.Tag y x i) (b:¬F.Tag x y j):
    F.incoming x y P+F.incoming y x P+2≤(F.rowsAt x P).card+(F.rowsAt y P).card:=by
  have:=F.minusIn x y P
  have:=F.minusIn y x P
  have:=card_pos.mpr (show ((F.rowsAt x P).filter (fun i=>¬F.Tag y x i)).Nonempty from
    ⟨i,mem_filter.mpr ⟨I,a⟩⟩)
  have:=card_pos.mpr (show ((F.rowsAt y P).filter (fun i=>¬F.Tag x y i)).Nonempty from
    ⟨j,mem_filter.mpr ⟨J,b⟩⟩)
  omega

theorem Board.room_match (F:Board 3 a (b+1) t)
    (xy:x≠y) (A:F.Inside i x P) (B:F.Inside j y P) (E:F.E (i,x,u)=F.E (j,y,u)) :
    F.incoming x y P+F.incoming y x P+2≤(F.rowsAt x P).card+(F.rowsAt y P).card:=by
  have I:i∈F.rowsAt x P:=Board.atRows.mpr (A 0)
  have J:j∈F.rowsAt y P:=Board.atRows.mpr (B 0)
  by_cases K:F.Tag y x i
  · have L:=K.matching xy A B E
    exact F.in_room L J (fun H=>H.elsewhere L J) (fun H=>H.elsewhere J L)
  by_cases L:F.Tag x y j
  · have G:=L.matching xy.symm B A E.symm
    exact F.in_room I G (fun H=>H.elsewhere I G) (fun H=>H.elsewhere G I)
  exact F.in_room I J K L

theorem Board.inTwoTwo (F:Board 3 a (b+1) t) (xy:x≠y)
    (m:2≤(F.rowsAt x P).card) (n:2≤(F.rowsAt y P).card) :
    F.incoming x y P+F.incoming y x P+2≤(F.rowsAt x P).card+(F.rowsAt y P).card:=by
  obtain ⟨i,I,j,J,U⟩:=one_lt_card.mp m
  obtain ⟨k,K,l,L,V⟩:=one_lt_card.mp n
  have X:F.DuoAt i j x P:=⟨U,Board.row_inside m I,Board.row_inside m J⟩
  have Y:F.DuoAt k l y P:=⟨V,Board.row_inside n K,Board.row_inside n L⟩
  obtain ⟨c,A,B⟩:=meet_two _ _ _ _ (X.distinct 0) (Y.distinct 0)
  obtain ⟨g,G⟩:=X.chooseAt A
  obtain ⟨h,H⟩:=Y.chooseAt B
  have R:=X.incl (G 0).1
  have S:=Y.incl (H 0).1
  exact F.room_match xy R S (R.join S ((G 0).2.trans (H 0).2.symm))

theorem Board.inOneThree (F:Board 3 a (b+1) t) (xy:x≠y) (A:F.Inside i x P)
    (n:3≤(F.rowsAt y P).card) : F.incoming x y P+F.incoming y x P+2≤(F.rowsAt x P).card+(F.rowsAt y P).card:=by
  obtain ⟨j,J,E⟩:=Board.at_three n (F.stemAt x i 0)
  have B:=Board.row_inside (by omega:2≤(F.rowsAt y P).card) J
  exact F.room_match xy A B (A.join B E.symm)


#print axioms Board.inOneThree
#print axioms Board.inTwoTwo

end
end Torus.Duplex.Ridge
