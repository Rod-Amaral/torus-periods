import TorusFiveSlabEight
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

variable {f g h k':ZMod 3→Fin t} {e:ZMod 3}

theorem Board.ChooseAt.more (X:F.ChooseAt i j x c (fun _=>i)) (Y:F.ChooseAt i j y c g)
    (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y)
    (R:F.SwitchRow j x y P) (big:3≤(F.rowsAt x P).card) (w:ZMod 3)
    (diff:F.stemAt y i w≠c) (other:∀v,F.stemAt x j 0≠F.stemAt y i v):
    (F.restrict3.picks x (fun _=>i)).card+2≤(F.pool x P).card:=by
  obtain ⟨k,K,E⟩:=Board.at_three big (F.stemAt y i w)
  have L:=Board.row_inside (by omega) K
  have D:=Board.three_still big K
  have G:F.stemAt x k w=F.stemAt y i w:=
    Eq.trans (show F.stemAt x k w=F.stemAt x k 0 by
      exact Classical.byContradiction (fun n=>D ⟨w,0,n⟩)) E
  have ik:i≠k:=by
    rintro rfl
    exact diff (E.symm.trans (X 0).2)
  have jk:j≠k:=by rintro rfl;exact other w E
  let S:=F.restrict3.picks x (fun _=>i)
  have U:F.S (j,x,w)∉S:=X.missingAt Y A B xy (.inr rfl)
    (fun e=>A.distinct w ((X w).2.trans e.symm))
  have V:F.S (k,x,w)∉S:=by
    intro H
    obtain ⟨u,_,T⟩:=mem_image.mp H
    have H1:F.h (i,y,w) ≡ F.h (k,x,w) [ZMOD (3^(b+1):ℕ)]:=
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (B.left.join L G.symm)
    have H2:¬F.h (i,x,u) ≡ F.h (k,x,w) [ZMOD (3^(b+1):ℕ)]:=fun e=>
      diff ((G.symm.trans (digitEq (by decide:0<3) (Nat.lt_succ_self b) e).symm).trans (X u).2)
    exact (F.ok (k,x,w) (i,y,w) (i,x,u) (by simp [xy]) (by simp [ik.symm])
      (by simp [xy.symm]) (Fair.turned T.symm) (Fair.chase H1 H2)).2.2 rfl
  have ne:F.S (j,x,w)≠F.S (k,x,w):=fun e=>jk (F.bin_inj xy w e)
  have imp:F.S (j,x,w)∉insert (F.S (k,x,w)) S:=by simp [U,ne]
  change S.card+1+1≤_
  rw [←card_insert_of_notMem V,←card_insert_of_notMem imp]
  apply card_le_card
  intro r W
  rcases mem_insert.mp W with rfl|W
  · exact Board.paired_pool xy A.right B.right w
  rcases mem_insert.mp W with rfl|W
  · exact Board.third_pool xy L D R w
  obtain ⟨v,_,rfl⟩:=mem_image.mp W
  exact Board.paired_pool xy A.left B.left v

#print axioms Board.ChooseAt.more

end
end Torus.Duplex.Ridge
