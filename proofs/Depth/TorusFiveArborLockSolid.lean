import TorusFiveArborLockThree
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.Inside.solidPay (A:F.Inside i x P) (B:F.Solid (i,x)) (C:F.Solid (j,y))
    (xy:x≠y) (eq:F.e (i,x)=F.e (j,y)):
    (F.pal (i,x)).card+(F.rowsAt x P).card≤(F.plots x P).card+1:=by
  let T:=(F.rowsAt x P).erase i
  have E:T.card+1=(F.rowsAt x P).card:=card_erase_add_one (Board.atRows.mpr (A 0))
  let G:=fun l=>F.S (l,x,0)
  have D:Disjoint (F.pal (i,x)) (T.image G):=by
    apply disjoint_left.mpr
    intro s R W
    obtain ⟨u,_,U⟩:=mem_image.mp R
    obtain ⟨l,H,L⟩:=mem_image.mp W
    exact (mem_erase.mp H).1 (F.reserve (u:=u) (v:=0) (by decide) xy B C eq (U.trans L.symm)).symm
  have Z:F.pal (i,x) ∪ T.image G ⊆ F.plots x P:=by
    apply union_subset
    · exact (A.paid_pool B C xy eq).trans (subset_union_left.trans (F.plotsBill x P))
    intro s W
    obtain ⟨l,H,L⟩:=mem_image.mp W
    exact mem_filter.mpr ⟨mem_univ _,.inr ⟨l,L,Board.atRows.mp (mem_erase.mp H).2⟩⟩
  have R:=card_le_card Z
  rw [card_union_of_disjoint D,card_image_of_injective _ (F.bin_inj xy 0)] at R
  omega

theorem Board.Inside.solidPair (A:F.Inside i x P) (B:F.Inside j y P)
    (xy:x≠y) (U:¬F.Moves i x b) (V:¬F.Moves j y b)
    (E:F.stemAt x i u=F.stemAt y j u):
    2+(F.rowsAt x P).card+(F.rowsAt y P).card≤(F.plots x P).card+(F.plots y P).card:=by
  have X:=A.solid U
  have Y:=B.solid V
  have H:F.e (i,x)=F.e (j,y):=(X u).symm.trans ((A.join B E).trans (Y u))
  have:=A.solidPay X Y xy H
  have:=B.solidPay Y X xy.symm H.symm
  have:=F.three_rate _ _ _ _ xy X Y H
  omega

end
end Torus.Duplex.Ridge
