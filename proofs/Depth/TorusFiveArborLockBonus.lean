import TorusFiveArborLockGain
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.Contact.bonus (C:F.Contact i j x y b P.val)
    (D:F.DuoAt i k x P) (M:F.Moves i x b) (N:(F.rowsAt x P).card=2):
    2≤F.gain x y P:=by
  have B:F.Inside j y P:=Board.inside_iff.mpr C.Y
  refine le_trans (by decide:2≤3*1) (F.gain_all D.left B ?_)
  intro r
  have V:(F.roll r).Contact i j x y b P.val:=by
    obtain ⟨u,U⟩:=C.same
    refine ⟨C.xy,fun v=>C.X (v+r),fun v=>C.Y (v+r),fun v=>C.A (v+r),fun v=>C.B (v+r),
      u-r,?_⟩
    simpa [Board.E,Board.roll] using U
  have W:=V.three (D.right.roll r) D.ne ((F.rollMove r).mpr M)
  have L:=(F.roll r).plotBase C.xy.symm P
  rw [F.rollRows r B] at L
  unfold Board.cost
  omega

theorem Board.Hinge.bonus (C:F.Hinge i j k x y P)
    (E:F.E (i,x,u)=F.E (k,y,u)) (N:(F.rowsAt x P).card=2) (R:(F.rowsAt y P).card=2):
    2≤F.gain x y P:=by
  have A:F.Inside i x P:=Board.inside_iff.mpr C.X
  have B:F.Inside j y P:=Board.inside_iff.mpr C.Y
  apply F.gain_once (c:=u) A B
  have V:(F.roll u).Hinge i j k x y P:=
    ⟨C.xy,fun v=>C.X (v+u),fun v=>C.Y (v+u),fun v=>C.A (v+u),fun v=>C.B (v+u),
      fun v=>C.K (v+u),fun v=>C.L (v+u),(F.rollMove u).mpr C.M⟩
  have W:=V.six (by simpa [Board.E,Board.roll] using E)
  unfold Board.cost
  omega

theorem Board.DuoAt.cover (D:F.DuoAt i j x P) (M:F.Moves i x b)
    (H:F.stemAt x i 0=c ∨ F.stemAt x j 0=c):∃u,F.stemAt x i u=c:=by
  by_contra! R
  have E:=(H.resolve_left (R 0))
  have K (u):F.stemAt x i u=F.stemAt x i 0:=
    (D.invariant u 0).1.resolve_right (fun L=>R u (L.trans E))
  obtain ⟨v,w,N⟩:=M
  exact N ((K v).trans (K w).symm)

theorem Board.DuoAt.motionGain (A:F.DuoAt i k x P) (B:F.DuoAt j l y P)
    (xy:x≠y) (M:F.Moves i x b)
    (I:F.Away i y b P.val) (J:F.Away j x b P.val)
    (N:(F.rowsAt x P).card=2) (R:(F.rowsAt y P).card=2):
    2≤F.gain x y P:=by
  obtain ⟨c,X,Y⟩:=meet_two _ _ _ _ (A.distinct 0) (B.distinct 0)
  obtain ⟨u,U⟩:=A.cover M X
  obtain ⟨g,G⟩:=B.chooseAt Y
  have H:=B.incl (G u).1
  have E:=A.left.join H (U.trans (G u).2.symm)
  rcases (Board.inside_iff.mp A.left).dichotomy (by decide) (g u) with W|W
  · have C:F.Hinge i j (g u) x y P:=
      ⟨xy,Board.inside_iff.mp A.left,Board.inside_iff.mp B.left,I,J,W,Board.inside_iff.mp H,M⟩
    exact C.bonus E N R
  have C:F.Contact i (g u) x y b P.val:=
    ⟨xy,Board.inside_iff.mp A.left,Board.inside_iff.mp H,I,W,u,E⟩
  exact C.bonus A M N

end
end Torus.Duplex.Ridge
