import TorusFiveArborWeftBill
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

variable {g:ZMod 3→Fin t}

theorem Board.DuoAt.bonus (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y)
    (n:3≤(F.rowsAt y P).card) (M:F.Moves j x b)
    (X:F.ChooseAt i j x c g) (Y:F.ChooseAt i j y c (fun _=>i))
    (dis:∀v,F.stemAt x i u≠F.stemAt y j v)
    (sep:∀u v,F.stemAt x j u≠F.stemAt y j v) (L:F.stemAt x i u≠c):
    (F.restrict3.picks y (fun _=>i)).card+2≤(F.pool y P).card:=by
  obtain ⟨k,K,U⟩:=Board.at_three n (F.stemAt x i u)
  have H:=Board.row_inside (by omega:2≤(F.rowsAt y P).card) K
  have E:=(H.still n u 0).trans U
  have N:=H.avoidPicks xy A.left E (fun v W=>L (W.trans (Y v).2))
  have J:=Y.reject (w:=u) X B A xy.symm (k:=j) (.inr rfl)
    (fun V=>B.distinct u ((Y u).2.trans V.symm))
  have D:F.S (j,y,u)≠F.S (k,y,u):=by
    intro W
    have R:j=k:=F.bin_inj xy.symm u W
    exact dis u (by rw [R,E])
  let Z:=F.restrict3.picks y (fun _=>i)
  have NN:F.S (j,y,u)∉insert (F.S (k,y,u)) Z:=by
    intro Q
    exact (mem_insert.mp Q).elim D J
  rw [show (F.restrict3.picks y (fun _=>i)).card+2=Z.card+1+1 from rfl,←card_insert_of_notMem N,←card_insert_of_notMem NN]
  apply card_le_card
  intro r R
  rcases mem_insert.mp R with rfl|U
  · exact Board.paired_pool xy.symm B.right A.right u
  rcases mem_insert.mp U with rfl|V
  · exact H.bill xy n A.right B.right M sep _
  exact Y.grant B A xy.symm V

#print axioms Board.DuoAt.bonus

end
end Torus.Duplex.Ridge
