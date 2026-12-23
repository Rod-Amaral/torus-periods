import TorusFiveArborLockBonus
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.differentRows (F:Board 3 a (b+1) t)
    (N:(F.rowsAt x P).card=2) (R:(F.rowsAt y P).card=2) (diff:F.rowsAt x P≠F.rowsAt y P):
    ∃i k,F.DuoAt i k x P ∧ F.Away i y b P.val:=by
  obtain ⟨i,I,J⟩:∃i∈F.rowsAt x P,i∉F.rowsAt y P:=by
    by_contra! L
    exact diff (eq_of_subset_of_card_le (fun i h=>L i h) (by omega))
  obtain ⟨j,U,l,V,G⟩:=one_lt_card.mp (by omega:1<(F.rowsAt x P).card)
  obtain ⟨k,K,D⟩:∃k∈F.rowsAt x P,i≠k:=by
    by_cases E:i=j
    · exact ⟨l,V,E.symm ▸ G⟩
    exact ⟨j,U,E⟩
  obtain ⟨z,Z⟩:=card_pos.mp (by omega:0<(F.rowsAt y P).card)
  have W:=Board.row_inside R.ge Z
  exact ⟨i,k,⟨D,Board.row_inside N.ge I,Board.row_inside N.ge K⟩,
    ((Board.inside_iff.mp W).dichotomy (by decide) i).resolve_left
      (fun H=>J (Board.atRows.mpr (Board.inside_iff.mpr H 0)))⟩

theorem Board.gainTwoTwo (F:Board 3 a (b+1) t) (xy:x≠y)
    (N:(F.rowsAt x P).card=2) (R:(F.rowsAt y P).card=2):
    2≤F.gain x y P:=by
  by_cases diff:F.rowsAt x P=F.rowsAt y P
  · obtain ⟨i,I,j,J,U⟩:=one_lt_card.mp (by omega:1<(F.rowsAt x P).card)
    have A:=Board.row_inside N.ge I
    have B:=Board.row_inside N.ge J
    rw [diff] at I J
    have C:=Board.row_inside R.ge I
    have D:=Board.row_inside R.ge J
    refine le_trans (by decide:2≤3*2) (F.gain_all A C ?_)
    intro r
    have X:(F.roll r).DuoAt i j x P:=⟨U,A.roll r,B.roll r⟩
    have Y:(F.roll r).DuoAt i j y P:=⟨U,C.roll r,D.roll r⟩
    have:=X.six Y xy
    have:= (F.roll r).plotPool x P
    have:= (F.roll r).plotPool y P
    unfold Board.cost
    omega
  obtain ⟨i,k,A,I⟩:=F.differentRows N R diff
  obtain ⟨j,l,B,J⟩:=F.differentRows R N (Ne.symm diff)
  by_cases M:F.Moves i x b
  · exact A.motionGain B xy M I J N R
  by_cases L:F.Moves j y b
  · rw [F.gain_comm]
    exact B.motionGain A xy.symm L J I R N
  obtain ⟨c,X,Y⟩:=meet_two _ _ _ _ (A.distinct 0) (B.distinct 0)
  obtain ⟨f,H⟩:=A.chooseAt X
  obtain ⟨g,G⟩:=B.chooseAt Y
  refine le_trans (by decide:2≤3*2) (F.gain_all A.left B.left ?_)
  intro r
  have K:=A.incl (H r).1
  have T:=B.incl (G r).1
  have S:¬(F.roll r).Moves (f r) x b:=fun D=>M (K.linked A.left ((F.rollMove r).mp D))
  have V:¬(F.roll r).Moves (g r) y b:=fun D=>L (T.linked B.left ((F.rollMove r).mp D))
  have E:(F.roll r).stemAt x (f r) 0=(F.roll r).stemAt y (g r) 0:=by
    simpa [Board.stemAt,Board.roll] using (H r).2.trans (G r).2.symm
  have W:=(K.roll r).solidPair (T.roll r) xy S V E
  rw [F.rollRows r A.left,F.rollRows r B.left] at W
  unfold Board.cost
  omega

end
end Torus.Duplex.Ridge
