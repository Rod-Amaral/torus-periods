import TorusFiveSlabCost
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.Inside.solid (A:F.Inside i x P) (B:¬F.Moves i x b):F.Solid (i,x):=by
  intro u
  exact A.join A (u:=u) (v:=0) (Classical.byContradiction (fun g=>B ⟨u,0,g⟩))

theorem Board.Inside.linked (A:F.Inside i x P) (B:F.Inside j x P)
    (M:F.Moves i x b):F.Moves j x b:=by
  by_cases ne:j=i
  · exact ne.symm ▸ M
  by_contra Z
  have H:=(F.sheet univ x).split (by decide) (mem_univ j) (mem_univ i) ne
  unfold Board.Moves at M Z
  push Not at Z
  obtain ⟨u,v,G⟩:=M
  exact G (H.calm (Board.inside_iff.mp B) (Board.inside_iff.mp A) Z u v)

theorem Board.many_here (F:Board 3 a (b+1) t) (xy:x≠y)
    (m:2≤(F.rowsAt x P).card) (n:3≤(F.rowsAt y P).card)
    (A:i∈F.rowsAt x P) (M:F.Moves i x b):
    (F.rowsAt x P).card≤2 ∧ 6≤(F.pool x P).card+(F.pool y P).card:=by
  have U:=Board.row_inside m A
  obtain ⟨h,H,j,J,N⟩:=one_lt_card.mp m
  have W:=Board.row_inside m H
  have V:=Board.row_inside m J
  have D:F.DuoAt h j x P:=⟨N,W,V⟩
  have E:F.DuoAt h j y P:=⟨N,W.cross (U.linked W M) xy n,V.cross (U.linked V M) xy n⟩
  exact ⟨by by_contra! R;exact Board.three_still R A M,D.six E xy⟩

theorem Board.at_three (H:3≤(F.rowsAt y P).card) (c:ZMod 3):
    ∃j∈F.rowsAt y P,F.stemAt y j 0=c:=by
  let f:=fun k=>F.stemAt y k 0
  have I:Set.InjOn f ↑(F.rowsAt y P):=fun _ a _ d e=>
    Board.stem_inj (Board.row_inside (by omega) a) (Board.row_inside (by omega) d) e
  have E:(F.rowsAt y P).image f=univ:=eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn I,card_univ,ZMod.card];exact H)
  exact mem_image.mp (show c∈(F.rowsAt y P).image f by rw [E];exact mem_univ _)

theorem Board.Inside.paid_pool (A:F.Inside i x P) (B:F.Solid (i,x)) (C:F.Solid (j,y))
    (xy:x≠y) (eq:F.e (i,x)=F.e (j,y)):
    F.pal (i,x)⊆F.pool x P:=by
  intro s h
  obtain ⟨u,_,rfl⟩:=mem_image.mp h
  refine mem_filter.mpr ⟨mem_univ _,⟨i,u,rfl⟩,?_⟩
  intro l v V
  have E:=F.reserve (u:=u) (v:=v) (by decide) xy B C eq V.symm
  subst l
  exact A v

#print axioms Board.many_here
#print axioms Board.Inside.paid_pool

end
end Torus.Duplex.Ridge
