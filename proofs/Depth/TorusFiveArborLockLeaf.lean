import TorusFiveArborLockPairs
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.gainLarge (F:Board 3 a (b+1) t) (xy:x≠y)
    (N:(F.rowsAt y P).card=3) (intact:F.intact x P):
    7*((F.rowsAt x P).card+(F.rowsAt y P).card)≤26+F.gain x y P:=by
  by_cases G:0<(F.rowsAt x P).card
  · obtain ⟨i,I⟩:=card_pos.mp G
    obtain ⟨j,J⟩:=card_pos.mp (by omega:0<(F.rowsAt y P).card)
    have A:=intact i I
    have B:=Board.row_inside (by omega:2≤(F.rowsAt y P).card) J
    by_cases M:2≤(F.rowsAt x P).card
    · have R:3*(3*(F.rowsAt x P).card-3)≤F.gain x y P:=by
        apply F.gain_all A B
        intro c
        have E:=(F.roll c).plotLarge (P:=P) xy
          (by rw [F.rollRows c A];exact M) (by rw [F.rollRows c B,N])
        rw [F.rollRows c A] at E
        unfold Board.cost
        omega
      omega
    have H:3*1≤F.gain x y P:=by
      apply F.gain_all A B
      intro c
      have E:=(A.roll c).oneThree xy (by rw [F.rollRows c B,N])
      unfold Board.cost
      omega
    omega
  omega

theorem Board.gainLeaf (F:Board 3 a (b+1) t) (P:ZMod (3^b))
    (I:F.intact 0 P) (J:F.intact 1 P):
    7*((F.rowsAt 0 P).card+(F.rowsAt 1 P).card)≤26+F.gain 0 1 P:=by
  have:=F.rows_small 0 P
  have:=F.rows_small 1 P
  by_cases M:(F.rowsAt 1 P).card=3
  · exact F.gainLarge (by decide) M I
  by_cases L:(F.rowsAt 0 P).card=3
  · have H:=F.gainLarge (by decide:(1:ZMod 2)≠0) L J
    rw [F.gain_comm] at H
    omega
  by_cases R:(F.rowsAt 0 P).card+(F.rowsAt 1 P).card≤3
  · omega
  have H:=F.gainTwoTwo (P:=P) (by decide:(0:ZMod 2)≠1) (by omega) (by omega)
  omega

end
end Torus.Duplex.Ridge
