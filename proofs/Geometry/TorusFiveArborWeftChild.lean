import TorusFiveArborWeftSeven
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

def Board.intact (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)):Prop:=
  ∀i∈F.rowsAt x P,F.Inside i x P

theorem Board.head (F:Board 3 a (b+1) t) (xy:x≠y)
    (n:3≤(F.rowsAt y P).card) (I:F.intact x P):
    5*((F.rowsAt x P).card+(F.rowsAt y P).card)≤
      18+(F.pool x P).card+(F.pool y P).card:=by
  have E:=F.rows_small x P
  have D:=F.rows_small y P
  by_cases L:2≤(F.rowsAt x P).card
  · by_cases S:∀i∈F.rowsAt x P,¬F.Moves i x b
    · have:=F.solid_sum xy L n S
      omega
    push Not at S
    obtain ⟨i,H,M⟩:=S
    have:=F.many_seven xy L n H M
    omega
  by_cases W:0<(F.rowsAt x P).card
  · obtain ⟨i,H⟩:=card_pos.mp W
    have:=F.oneThree xy (I i H) n
    omega
  omega

theorem Board.intact_cost (F:Board 3 a (b+1) t) (P:ZMod (3^b))
    (I:F.intact 0 P) (J:F.intact 1 P):
    5*((F.rowsAt 0 P).card+(F.rowsAt 1 P).card)≤
      18+(F.pool 0 P).card+(F.pool 1 P).card:=by
  by_cases L:3≤(F.rowsAt 1 P).card
  · exact F.head (by decide) L I
  by_cases R:3≤(F.rowsAt 0 P).card
  · have:=F.head (by decide:(1:ZMod 2)≠0) R J
    omega
  by_cases W:(F.rowsAt 0 P).card+(F.rowsAt 1 P).card≤3
  · omega
  have:=F.twoTwo (P:=P) (by decide:(0:ZMod 2)≠1) (by omega) (by omega)
  omega

theorem Board.atOne (F:Board 3 a 1 t):
    5*t≤2^a+3*3^1:=by
  have H (x:ZMod 2) (P:ZMod (3^0)):F.intact x P:=by
    intro i _ u
    change (_:ZMod 1)=_
    exact Subsingleton.elim _ _
  have E:=sum_le_sum (s:=univ) (fun P _=>F.intact_cost P (H 0 P) (H 1 P))
  rw [←mul_sum,sum_add_distrib,F.rows_total,F.rows_total,sum_add_distrib,sum_add_distrib,
      sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  have:=F.pool_total 0
  have:=F.pool_total 1
  norm_num at E ⊢
  omega

#print axioms Board.intact_cost
#print axioms Board.atOne

end
end Torus.Duplex.Ridge
