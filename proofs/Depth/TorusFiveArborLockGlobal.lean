import TorusFiveArborLockLeaf
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.gainFamily (F:Board 3 a (b+2) t) (P:ZMod (3^b)):
    ∑Q∈Board.parts P,7*((F.rowsAt 0 Q).card+(F.rowsAt 1 Q).card)≤
      78+∑Q∈Board.parts P,F.gain 0 1 Q:=by
  by_cases G:∀Q∈Board.parts P,F.intact 0 Q ∧ F.intact 1 Q
  · have R:=sum_le_sum (s:=Board.parts P) (fun Q h=>F.gainLeaf Q (G Q h).1 (G Q h).2)
    rw [sum_add_distrib (f:=fun _=>26),sum_const,smul_eq_mul] at R
    have:=Board.parts_count P
    omega
  push Not at G
  obtain ⟨Q,H,U⟩:=G
  have B:(F.families 0 P).card+(F.families 1 P).card≤11:=by
    by_cases E:F.intact 0 Q
    · have:=F.lowParent (y:=0) H (U E)
      omega
    exact F.lowParent H E
  rw [←mul_sum,sum_add_distrib,F.countParts,F.countParts]
  omega

theorem Board.gainGlobal (F:Board 3 a (b+1) t):
    (∑Q,7*((F.rowsAt 0 Q).card+(F.rowsAt 1 Q).card))≤26*3^b+∑Q,F.gain 0 1 Q:=by
  cases b with
  | zero=>
    have H (x:ZMod 2) (P:ZMod (3^0)):F.intact x P:=by
      intro i _ u
      change (_:ZMod 1)=_
      exact Subsingleton.elim _ _
    have R:=sum_le_sum (s:=univ) (fun Q _=>F.gainLeaf Q (H 0 Q) (H 1 Q))
    rw [sum_add_distrib (f:=fun _=>26),sum_const,card_univ,ZMod.card,smul_eq_mul] at R
    omega
  | succ b=>
    have H:=sum_le_sum (s:=univ) (fun P _=>F.gainFamily P)
    rw [Board.byFamily,sum_add_distrib (f:=fun _=>78),sum_const,card_univ,ZMod.card,smul_eq_mul,
      Board.byFamily] at H
    rw [show 26*3^(b+1)=3^b*78 by ring]
    omega

theorem Board.lockRate (F:Board 3 a (b+1) t):
    30*t≤9*2^a+13*3^(b+1):=by
  have H:=F.gainGlobal
  rw [←mul_sum,sum_add_distrib,F.rows_total,F.rows_total] at H
  have:=F.total_gain (by decide:(0:ZMod 2)≠1)
  rw [pow_succ 3 b]
  omega

theorem Board.lock_all {a b t:ℕ} (F:Board 3 a b t) (large:2≤t):30*t≤9*2^a+13*3^b:=by
  cases b with
  | zero=>
    have H:=Fintype.card_le_of_injective _ (F.col_inj (by decide) 0 0)
    rw [Fintype.card_fin,ZMod.card,pow_zero] at H
    omega
  | succ b=>exact F.lockRate

#print axioms Board.lock_all

end
end Torus.Duplex.Ridge
