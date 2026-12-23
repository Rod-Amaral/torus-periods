import TorusFiveSlabSolid
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.three_side (F:Board 3 a (b+1) t) (xy:x≠y)
    (n:3≤(F.rowsAt y P).card) :
    6*((F.rowsAt x P).card+(F.rowsAt y P).card)≤
      24+((F.pool x P).card+(F.pool y P).card):=by
  have E:=F.rows_small x P
  have D:=F.rows_small y P
  by_cases L:2≤(F.rowsAt x P).card
  · by_cases S:∀i∈F.rowsAt x P,¬F.Moves i x b
    · have:=F.solid_sum xy L n S
      omega
    push Not at S
    obtain ⟨i,H,M⟩:=S
    have:=F.many_here xy L n H M
    omega
  omega

theorem Board.per_group (F:Board 3 a (b+1) t) (P:ZMod (3^b)):
    6*((F.rowsAt 0 P).card+(F.rowsAt 1 P).card)≤
      24+((F.pool 0 P).card+(F.pool 1 P).card):=by
  by_cases L:3≤(F.rowsAt 1 P).card
  · exact F.three_side (by decide) L
  by_cases R:3≤(F.rowsAt 0 P).card
  · have:=F.three_side (by decide:(1:ZMod 2)≠0) R
    omega
  omega

theorem Board.coupled (F:Board 3 a (b+1) t):
    6*t≤2^a+4*3^(b+1):=by
  have A:=F.pool_total 0
  have B:=F.pool_total 1
  have E:=sum_le_sum (s:=univ) (fun P _=>F.per_group P)
  rw [←mul_sum,sum_add_distrib,F.rows_total,F.rows_total,sum_add_distrib,sum_const,
    card_univ,ZMod.card,smul_eq_mul,sum_add_distrib] at E
  rw [pow_succ 3 b]
  omega

theorem Board.coupled_for {a b t:ℕ} (F:Board 3 a b t) (large:2≤t):
    6*t≤2^a+4*3^b:=by
  cases b with
  | zero=>
    have H:=Fintype.card_le_of_injective _ (F.col_inj (by decide) 0 0)
    rw [Fintype.card_fin,ZMod.card,pow_zero] at H
    omega
  | succ b=>exact F.coupled

#print axioms Board.coupled_for

end
end Torus.Duplex.Ridge
