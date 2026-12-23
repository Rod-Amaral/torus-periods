import TorusFiveSlabBank
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.charged_three (F:Board 3 a (b+1) t) (xy:x≠y)
    (n:3≤(F.rowsAt y P).card) :
    5*((F.rowsAt x P).card+(F.rowsAt y P).card)≤
      18+((F.bank x P).card+(F.bank y P).card):=by
  have U:=F.pool_bank x P
  have V:=F.pool_bank y P
  have S:=F.rows_bank xy P
  have T:=F.rows_bank xy.symm P
  have E:=F.rows_small x P
  have D:=F.rows_small y P
  by_cases L:2≤(F.rowsAt x P).card
  · by_cases S:∀i∈F.rowsAt x P,¬F.Moves i x b
    · have:=F.solid_sum xy L n S
      omega
    push Not at S
    obtain ⟨i,H,M⟩:=S
    have:=F.five_moving xy L n H M
    omega
  omega

theorem Board.five_per (F:Board 3 a (b+1) t) (P:ZMod (3^b)):
    5*((F.rowsAt 0 P).card+(F.rowsAt 1 P).card)≤
      18+((F.bank 0 P).card+(F.bank 1 P).card):=by
  have S:=F.rows_bank (by decide:(0:ZMod 2)≠1) P
  have T:=F.rows_bank (by decide:(1:ZMod 2)≠0) P
  by_cases L:3≤(F.rowsAt 1 P).card
  · exact F.charged_three (by decide) L
  by_cases R:3≤(F.rowsAt 0 P).card
  · have:=F.charged_three (by decide:(1:ZMod 2)≠0) R
    omega
  omega

theorem Board.merged (F:Board 3 a (b+1) t):
    5*t≤2^a+3*3^(b+1):=by
  have A:=F.bank_total (by decide:(0:ZMod 2)≠1)
  have B:=F.bank_total (by decide:(1:ZMod 2)≠0)
  have E:=sum_le_sum (s:=univ) (fun P _=>F.five_per P)
  rw [←mul_sum,sum_add_distrib,F.rows_total,F.rows_total,sum_add_distrib,sum_const,
    card_univ,ZMod.card,smul_eq_mul,sum_add_distrib] at E
  rw [pow_succ 3 b]
  omega

theorem Board.merged_for {a b t:ℕ} (F:Board 3 a b t) (large:2≤t):
    5*t≤2^a+3*3^b:=by
  cases b with
  | zero=>
    have H:=Fintype.card_le_of_injective _ (F.col_inj (by decide) 0 0)
    rw [Fintype.card_fin,ZMod.card,pow_zero] at H
    omega
  | succ b=>exact F.merged

#print axioms Board.merged_for

end
end Torus.Duplex.Ridge
