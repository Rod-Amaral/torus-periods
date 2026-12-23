import TorusFiveArborWeftStable
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.move_flow (F:Board 3 a (b+1) t) (xy:x≠y)
    (m:2≤(F.rowsAt x P).card) (n:3≤(F.rowsAt y P).card)
    (M:F.Moves j x b) (A:F.Inside j x P) (B:F.Inside j y P)
    (sep:∀u v,F.stemAt x j u≠F.stemAt y j v):
    1+F.incoming x y P+F.incoming y x P≤F.outgoing y x P:=by
  have U:j∈F.rowsAt x P:=Board.atRows.mpr (A 0)
  have HI:(F.rowsAt x P).card≤2:=by
    by_contra! R
    exact Board.three_still R U M
  have Z (i) (I:i∈F.rowsAt x P):i∈F.rowsAt y P:=by
    have V:=Board.row_inside m I
    exact Board.atRows.mpr (V.cross (A.linked V M) xy n 0)
  have K (i) (I:i∈F.rowsAt y P) (L:i∉F.rowsAt x P):F.Tag y x i:=by
    have W:=Board.row_inside (by omega:2≤(F.rowsAt y P).card) I
    have Y:=(Board.inside_iff.mp A).dichotomy (by decide) i
    have R:=Y.resolve_left (fun H=>L (Board.atRows.mpr (Board.inside_iff.mpr H 0)))
    have ne:i≠j:=fun E=>L (E.symm ▸ U)
    refine ⟨fun E=>L (Board.atRows.mpr (E.symm.trans (W 0))),j,(W 0).trans (B 0).symm,
      (B 0).trans (A 0).symm,?_⟩
    intro T big hi hj d lt H
    exact H.pin big lt (by decide) hi hj ne xy.symm (Board.inside_iff.mp W)
      R (Board.inside_iff.mp B) (Board.inside_iff.mp A) (Board.three_still n I) M sep
  have X:F.incoming x y P=0:=by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun i W=>
      (mem_filter.mp W).2.elsewhere (mem_filter.mp W).1 (Z _ (mem_filter.mp W).1))
  have Y:F.incoming y x P=0:=by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i W
    obtain ⟨I,Q⟩:=mem_filter.mp W
    exact (K i I (Q.elsewhere I)).opposite Q
  obtain ⟨i,I,J⟩:∃i∈F.rowsAt y P,i∉F.rowsAt x P:=by
    by_contra! R
    have H:=card_le_card (show F.rowsAt y P⊆F.rowsAt x P from fun i h=>R i h)
    omega
  rw [X,Y,add_zero,add_zero]
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨I,K _ I J⟩⟩

#print axioms Board.move_flow

end
end Torus.Duplex.Ridge
