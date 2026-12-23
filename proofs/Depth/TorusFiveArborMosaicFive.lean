import TorusFiveArborMosaicEight
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.DuoAt.intervalEight (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y)
    (n:3≤(F.rowsAt y P).card) (M:F.Moves i x b)
    (C:F.stemAt x i 0=c ∨ F.stemAt x j 0=c) (U:F.stemAt y i 0=c):
    8≤(F.plots x P).card+(F.plots y P).card:=by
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
    exact le_trans (A.both B xy X Y Z W L) (Nat.add_le_add (F.plotPool x P) (F.plotPool y P))
  have D (v):F.stemAt x i u≠F.stemAt y j v:=fun e=>K ((B.right.still n 0 v).trans e.symm)
  have J:F.stemAt x j u=c:=by
    rcases (X u).1 with e|e
    · exact (L (by simpa only [e] using (X u).2)).elim
    simpa only [e] using (X u).2
  have sep (w v):F.stemAt x j w≠F.stemAt y j v:=by
    rcases (A.invariant w u).2 with e|e
    · exact fun E=>D v (e.symm.trans E)
    exact fun E=>B.distinct v ((Y v).2.trans (J.symm.trans (e.symm.trans E)))
  have X₀:i∈F.rowsAt x P:=Board.atRows.mpr (A.left 0)
  have Y₀:j∈F.rowsAt x P:=Board.atRows.mpr (A.right 0)
  have HI:(F.rowsAt x P).card≤2:=by
    by_contra! R
    exact Board.three_still R X₀ M
  obtain ⟨k,I,V⟩:∃k∈F.rowsAt y P,k∉F.rowsAt x P:=by
    by_contra! R
    have H:=card_le_card (show F.rowsAt y P⊆F.rowsAt x P from fun i h=>R i h)
    omega
  have K₀:=Board.row_inside (by omega:2≤(F.rowsAt y P).card) I
  have R:=((Board.inside_iff.mp A.left).dichotomy (by decide) k).resolve_left
    (fun H=>V (Board.atRows.mpr (Board.inside_iff.mpr H 0)))
  have kj:k≠j:=fun e=>V (e.symm ▸ Y₀)
  have ki:k≠i:=fun e=>V (e.symm ▸ X₀)
  have E:F.Link k j y x b P.val:=
    ⟨xy.symm,kj,Board.inside_iff.mp K₀,R,Board.inside_iff.mp B.right,Board.inside_iff.mp A.right,
      Board.three_still n I,A.left.linked A.right M,sep⟩
  refine E.eight ?_ B.left A.left ki A.ne.symm
  intro l H
  have W:F.Inside l x P:=Board.inside_iff.mpr H
  exact Board.inside_iff.mp (W.cross (A.left.linked W M) xy n)

theorem Board.many_eight (F:Board 3 a (b+1) t) (xy:x≠y)
    (m:2≤(F.rowsAt x P).card) (n:3≤(F.rowsAt y P).card)
    (A:i∈F.rowsAt x P) (M:F.Moves i x b):
    (F.rowsAt x P).card≤2 ∧ 8≤(F.plots x P).card+(F.plots y P).card:=by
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
  · exact D.intervalEight E xy n (U.linked W M) X R
  exact Board.DuoAt.intervalEight (i:=j) (j:=h) ⟨N.symm,V,W⟩ ⟨N.symm,Z,Y⟩ xy n
    (U.linked V M) X.symm R

#print axioms Board.many_eight

end
end Torus.Duplex.Ridge
