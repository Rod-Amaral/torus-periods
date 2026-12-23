import TorusFiveArborWeftRate
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

def Board.items (F:Board 3 a (b+1) t) (x y:ZMod 2) (P:ZMod (3^b)):ℕ:=
  9*(F.rowsAt x P).card+F.incoming x y P
def Board.credit (F:Board 3 a (b+1) t) (x y:ZMod 2) (P:ZMod (3^b)):ℕ:=
  2*(F.billable x P).card+F.outgoing x y P

theorem Board.headCost (F:Board 3 a (b+1) t) (xy:x≠y)
    (n:3≤(F.rowsAt y P).card) (I:F.intact x P):
    F.items x y P+F.items y x P≤30+F.credit x y P+F.credit y x P:=by
  unfold Board.items Board.credit
  have E:=F.rows_small x P
  have D:=F.rows_small y P
  have:=F.baseline xy P
  have:=F.baseline xy.symm P
  have:=F.poolBill x P
  have:=F.poolBill y P
  by_cases L:2≤(F.rowsAt x P).card
  · have:=F.in_good xy L n
    by_cases S:∀i∈F.rowsAt x P,¬F.Moves i x b
    · have:=F.solid_sum xy L n S
      omega
    push Not at S
    obtain ⟨i,H,M⟩:=S
    have:=F.many_seven xy L n H M
    rcases F.movesPay xy L n H M with U|U <;> omega
  by_cases W:0<(F.rowsAt x P).card
  · obtain ⟨i,H⟩:=card_pos.mp W
    have:=F.inOneThree xy (I i H) n
    omega
  have:=F.incoming_le x y P
  have:=F.incoming_le y x P
  omega

theorem Board.leafCost (F:Board 3 a (b+1) t) (P:ZMod (3^b))
    (I:F.intact 0 P) (J:F.intact 1 P):
    F.items 0 1 P+F.items 1 0 P≤30+F.credit 0 1 P+F.credit 1 0 P:=by
  by_cases L:3≤(F.rowsAt 1 P).card
  · exact F.headCost (by decide) L I
  by_cases R:3≤(F.rowsAt 0 P).card
  · have:=F.headCost (by decide:(1:ZMod 2)≠0) R J
    omega
  unfold Board.items Board.credit
  have:=F.baseline (by decide:(0:ZMod 2)≠1) P
  have:=F.baseline (by decide:(1:ZMod 2)≠0) P
  have:=F.incoming_le 0 1 P
  have:=F.incoming_le 1 0 P
  by_cases W:(F.rowsAt 0 P).card+(F.rowsAt 1 P).card≤3
  · omega
  have:=F.inTwoTwo (P:=P) (by decide:(0:ZMod 2)≠1) (by omega) (by omega)
  omega

#print axioms Board.leafCost

end
end Torus.Duplex.Ridge
