import TorusFiveArborLockSolid
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.Inside.different (B:F.Inside j y P) (A:F.Inside j x P)
    (xy:x≠y) (M:F.Moves j y b) (V:¬F.Moves j x b):∃v w,F.S (j,y,v)≠F.S (j,y,w):=by
  have Y:=Board.inside_iff.mp B
  have X:=Board.inside_iff.mp A
  obtain ⟨v,w,N⟩:=M
  refine ⟨v,w,?_⟩
  intro E
  let c:=(w-v)/(dig 3 (3^b) (F.h (j,y,w))-dig 3 (3^b) (F.h (j,y,v)))
  let z:=v+(dig 3 (3^b) (F.h (j,x,0))-dig 3 (3^b) (F.h (j,y,v)))*c
  have K:∀u,dig 3 (3^b) (F.h (j,x,u))=dig 3 (3^b) (F.h (j,x,0)):=by
    intro r
    exact not_not.mp (fun R => V ⟨r,0,R⟩)
  have L:=Fair.ray (n:=3^(b+2)) (s:=v) (r:=w) (z:=z) (c:=c)
    ((Y w).trans (Y v).symm) ((X z).trans (Y v).symm)
    (by unfold c;field_simp [sub_ne_zero.mpr N.symm]) (by rw [K z];exact add_sub_cancel_left _ _)
  have vw:v≠w:=by rintro rfl;exact N rfl
  exact (F.ok (j,y,v) (j,y,w) (j,x,z) (by simp [vw]) (by simp [xy.symm])
    (by simp [xy.symm]) (Fair.twin E) L).1 rfl

theorem Board.Inside.oneThree (A:F.Inside i x P) (xy:x≠y) (n:3≤(F.rowsAt y P).card):
    5≤(F.plots x P).card+(F.plots y P).card:=by
  by_cases M:F.Moves i x b
  · have B:=A.cross M xy n
    obtain ⟨v,w,N⟩:=A.different B xy.symm M (Board.three_still n (Board.atRows.mpr (B 0)))
    have T:1<(F.pool x P).card:=one_lt_card.mpr
      ⟨_,Board.paired_pool xy A B v,_,Board.paired_pool xy A B w,N⟩
    have:=F.plotPool x P
    have:=F.plotBase xy.symm P
    omega
  obtain ⟨j,J,E⟩:=Board.at_three n (F.stemAt x i 0)
  have L:=Board.row_inside (by omega:2≤(F.rowsAt y P).card) J
  have:=A.solidPair L xy M (Board.three_still n J) E.symm
  omega

end
end Torus.Duplex.Ridge
