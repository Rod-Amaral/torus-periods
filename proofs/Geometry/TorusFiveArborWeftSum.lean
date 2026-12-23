import TorusFiveArborWeftMove
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+2) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {Q:ZMod (3^(b+1))} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.tripleCost (F:Board 3 a (b+2) t) (P:ZMod (3^b)):
    5*((F.families 0 P).card+(F.families 1 P).card)≤54+(F.funds 0 P).card+(F.funds 1 P).card:=by
  by_cases G:∀Q∈Board.parts P,F.intact 0 Q ∧ F.intact 1 Q
  · have R:=sum_le_sum (s:=Board.parts P) (fun Q h=>F.intact_cost Q (G Q h).1 (G Q h).2)
    rw [←mul_sum,sum_add_distrib,F.countParts,F.countParts,sum_add_distrib,sum_add_distrib,
      sum_const,smul_eq_mul] at R
    have:=Board.parts_count P
    have:=F.pool_funds 0 P
    have:=F.pool_funds 1 P
    omega
  push Not at G
  obtain ⟨Q,H,U⟩:=G
  by_cases E:F.intact 0 Q
  · have:=F.unsteady (by decide:(1:ZMod 2)≠0) H (U E)
    omega
  exact F.unsteady (by decide) H E

theorem Board.five (F:Board 3 a (b+2) t):5*t≤2^a+3*3^(b+2):=by
  have E:=sum_le_sum (s:=univ) (fun P _=>F.tripleCost P)
  rw [←mul_sum,sum_add_distrib,F.families_total,F.families_total,sum_add_distrib,sum_add_distrib,
      sum_const,card_univ,ZMod.card,smul_eq_mul] at E
  have:=F.funds_total 0
  have:=F.funds_total 1
  rw [pow_add]
  norm_num
  omega

theorem Board.five_for {a b t:ℕ} (F:Board 3 a b t) (large:2≤t):
    5*t≤2^a+3*3^b:=by
  match b with
  | 0=>
    have H:=Fintype.card_le_of_injective _ (F.col_inj (by decide) 0 0)
    rw [Fintype.card_fin,ZMod.card,pow_zero] at H
    omega
  | 1=>exact F.atOne
  | b+2=>exact F.five

#print axioms Board.five_for

end
end Torus.Duplex.Ridge
