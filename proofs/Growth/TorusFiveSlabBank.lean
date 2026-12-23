import TorusFiveSlabSeven
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

def Board.bank (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)) :=
    F.pool x P ∪ (F.rowsAt x P).image (fun i=>F.S (i,x,0))

theorem Board.pool_bank (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)):
    (F.pool x P).card≤(F.bank x P).card:=card_le_card subset_union_left

theorem Board.rows_bank (F:Board 3 a (b+1) t) (xy:x≠y) (P:ZMod (3^b)):
    (F.rowsAt x P).card≤(F.bank x P).card:=by
  unfold Board.bank
  have E:=card_image_of_injective (F.rowsAt x P) (F.bin_inj xy 0)
  exact E.ge.trans (card_le_card subset_union_right)

theorem Board.bank_total (F:Board 3 a (b+1) t) (xy:x≠y):
    ∑ P,(F.bank x P).card≤2^a:=by
  have E:(↑(univ:Finset (ZMod (3^b))):Set (ZMod (3^b))).PairwiseDisjoint (F.bank x):=by
    intro P _ Q _ ne
    apply disjoint_left.mpr
    intro u hu hv
    apply ne
    rcases mem_union.mp hu with H|H <;> rcases mem_union.mp hv with J|J
    · obtain ⟨i,v,g⟩:=(mem_filter.mp H).2.1
      exact ((mem_filter.mp H).2.2 i v g).symm.trans ((mem_filter.mp J).2.2 i v g)
    · obtain ⟨i,I,g⟩:=mem_image.mp J
      exact ((mem_filter.mp H).2.2 i 0 g).symm.trans (Board.atRows.mp I)
    · obtain ⟨i,I,g⟩:=mem_image.mp H
      exact (Board.atRows.mp I).symm.trans ((mem_filter.mp J).2.2 i 0 g)
    obtain ⟨i,I,U⟩:=mem_image.mp H
    obtain ⟨j,J,V⟩:=mem_image.mp J
    have ij:=F.bin_inj xy 0 (U.trans V.symm)
    subst j
    exact (Board.atRows.mp I).symm.trans (Board.atRows.mp J)
  have L:=card_le_univ (univ.biUnion (F.bank x))
  rwa [card_biUnion E,ZMod.card] at L

theorem Board.five_moving (F:Board 3 a (b+1) t) (xy:x≠y)
    (m:2≤(F.rowsAt x P).card) (n:3≤(F.rowsAt y P).card)
    (A:i∈F.rowsAt x P) (M:F.Moves i x b):
    (F.rowsAt x P).card≤2 ∧ 7≤(F.pool x P).card+(F.pool y P).card:=by
  have U:=Board.row_inside m A
  obtain ⟨h,H,j,J,N⟩:=one_lt_card.mp m
  have W:=Board.row_inside m H
  have V:=Board.row_inside m J
  have D:F.DuoAt h j x P:=⟨N,W,V⟩
  have E:F.DuoAt h j y P:=⟨N,W.cross (U.linked W M) xy n,V.cross (U.linked V M) xy n⟩
  exact ⟨by by_contra! R;exact Board.three_still R A M,
    by rw [add_comm];exact E.seven D xy.symm n (U.linked W M)⟩

#print axioms Board.five_moving
#print axioms Board.bank_total

end
end Torus.Duplex.Ridge
