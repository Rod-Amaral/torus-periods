import TorusFiveArborWeftBonus
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.DuoAt.single (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y)
    (n:3≤(F.rowsAt y P).card) (M:F.Moves i x b)
    (C:F.stemAt x i 0=c ∨ F.stemAt x j 0=c) (U:F.stemAt y i 0=c):
    7≤(F.pool x P).card+(F.pool y P).card:=by
  obtain ⟨g,X⟩:=A.chooseAt C
  have Y:F.ChooseAt i j y c (fun _=>i):=fun w=>⟨.inl rfl,(B.left.still n w 0).trans U⟩
  obtain ⟨u,L⟩:∃u,F.stemAt x i u≠c:=by
    by_contra! R
    obtain ⟨u,v,G⟩:=M
    exact G ((R u).trans (R v).symm)
  obtain ⟨z,Z⟩:=A.chooseAt ((A.invariant u 0).1.imp Eq.symm Eq.symm)
  by_cases K:F.stemAt y j 0=F.stemAt x i u
  · have W:F.ChooseAt i j y (F.stemAt x i u) (fun _=>j):=
      fun w=>⟨.inr rfl,(B.right.still n w 0).trans K⟩
    exact le_trans (by decide:7≤8) (A.both B xy X Y Z W L)
  have D (v):F.stemAt x i u≠F.stemAt y j v:=fun e=>K ((B.right.still n 0 v).trans e.symm)
  have J:F.stemAt x j u=c:=by
    rcases (X u).1 with e|e
    · exact (L (by simpa only [e] using (X u).2)).elim
    simpa only [e] using (X u).2
  have sep (w v):F.stemAt x j w≠F.stemAt y j v:=by
    rcases (A.invariant w u).2 with e|e
    · exact fun E=>D v (e.symm.trans E)
    exact fun E=>B.distinct v ((Y v).2.trans (J.symm.trans (e.symm.trans E)))
  have S:=A.bonus B xy n (A.left.linked A.right M) X Y D sep L
  have T:=X.extra Y A B xy
  have R:=Fair.picked_cost (F:=F.restrict3) (P:=g) (Q:=fun _=>i) xy
    (fun u=>(X u).1) (fun u=>(Y u).1) (X.same Y A B)
  omega

theorem Board.many_seven (F:Board 3 a (b+1) t) (xy:x≠y)
    (m:2≤(F.rowsAt x P).card) (n:3≤(F.rowsAt y P).card)
    (A:i∈F.rowsAt x P) (M:F.Moves i x b):
    (F.rowsAt x P).card≤2 ∧ 7≤(F.pool x P).card+(F.pool y P).card:=by
  have U:=Board.row_inside m A
  obtain ⟨h,H,j,J,N⟩:=one_lt_card.mp m
  have W:=Board.row_inside m H
  have V:=Board.row_inside m J
  have Y:=W.cross (U.linked W M) xy n
  have Z:=V.cross (U.linked V M) xy n
  have D:F.DuoAt h j x P:=⟨N,W,V⟩
  have E:F.DuoAt h j y P:=⟨N,Y,Z⟩
  refine ⟨by by_contra! R;exact Board.three_still R A M,?_⟩
  obtain ⟨c,X,R|R⟩:=meet_two _ _ _ _ (D.distinct 0) (E.distinct 0)
  · exact D.single E xy n (U.linked W M) X R
  exact Board.DuoAt.single (i:=j) (j:=h) ⟨N.symm,V,W⟩ ⟨N.symm,Z,Y⟩ xy n
    (U.linked V M) X.symm R

#print axioms Board.many_seven

end
end Torus.Duplex.Ridge
