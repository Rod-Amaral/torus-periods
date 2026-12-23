import TorusFiveSlabMore
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

variable {f g h k':ZMod 3→Fin t} {e:ZMod 3}

theorem Board.DuoAt.seven_first
    (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y)
    (big:3≤(F.rowsAt x P).card) (M:F.Moves i y b)
    (E:F.stemAt y i 0=F.stemAt x i 0 ∨ F.stemAt y j 0=F.stemAt x i 0):
    7≤(F.pool x P).card+(F.pool y P).card:=by
  let c:=F.stemAt x i 0
  have C:=Board.three_still big (Board.atRows.mpr (A.left 0))
  have D:=Board.three_still big (Board.atRows.mpr (A.right 0))
  have X:F.ChooseAt i j x c (fun _=>i):=fun u=>⟨.inl rfl,
    Classical.byContradiction (fun n=>C ⟨u,0,n⟩)⟩
  obtain ⟨g,G⟩:=B.chooseAt E
  by_cases L:F.stemAt y i 0=F.stemAt x j 0 ∨ F.stemAt y j 0=F.stemAt x j 0
  · obtain ⟨g',G'⟩:=B.chooseAt L
    have X':F.ChooseAt i j x (F.stemAt x j 0) (fun _=>j):=fun u=>⟨.inr rfl,
      Classical.byContradiction (fun n=>D ⟨u,0,n⟩)⟩
    exact le_trans (by decide:7≤8) (X.eight G X' G' A B xy (A.distinct 0))
  have U (v):F.stemAt x j 0≠F.stemAt y i v:=by
    intro N
    exact L ((B.invariant v 0).1.imp (fun g=>g.symm.trans N.symm) (fun g=>g.symm.trans N.symm))
  have H (u v):F.stemAt x j u≠F.stemAt y j v:=by
    intro N
    have Q:F.stemAt x j u=F.stemAt x j 0:=Classical.byContradiction (fun n=>D ⟨u,0,n⟩)
    rw [Q] at N
    exact L ((B.invariant v 0).2.imp (fun g=>g.symm.trans N.symm) (fun g=>g.symm.trans N.symm))
  have R:F.SwitchRow j x y P:=⟨A.right,B.right,H,B.left.linked B.right M⟩
  obtain ⟨w,W⟩:∃w,F.stemAt y i w≠c:=by
    by_contra! h
    obtain ⟨v,w,N⟩:=M
    exact N ((h v).trans (h w).symm)
  have L1:=X.more G A B xy R big w W U
  have L2:=G.extra X B A xy.symm
  have L3:=Fair.picked_cost (F:=F.restrict3) (P:=fun _=>i) (Q:=g) xy
    (fun u=>(X u).1) (fun u=>(G u).1) (X.same G A B)
  omega

theorem Board.DuoAt.seven
    (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y)
    (big:3≤(F.rowsAt x P).card) (M:F.Moves i y b):
    7≤(F.pool x P).card+(F.pool y P).card:=by
  obtain ⟨c,X,Y⟩:=meet_two _ _ _ _ (A.distinct 0) (B.distinct 0)
  rcases X with rfl|rfl
  · exact A.seven_first B xy big M Y
  have D:F.DuoAt j i x P:=⟨A.ne.symm,A.right,A.left⟩
  have E:F.DuoAt j i y P:=⟨B.ne.symm,B.right,B.left⟩
  exact D.seven_first E xy big (B.left.linked B.right M) Y.symm

#print axioms Board.DuoAt.seven

end
end Torus.Duplex.Ridge
