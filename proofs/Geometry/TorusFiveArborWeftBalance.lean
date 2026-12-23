import TorusFiveArborWeftNetFamily
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.collect (F:Board 3 a (b+1) t) (xy:x≠y):
    ∑P,(F.billable x P).card≤2^a:=by
  have E:(↑(univ:Finset (ZMod (3^b))):Set (ZMod (3^b))).PairwiseDisjoint (F.billable x):=by
    intro P _ Q _ ne
    apply disjoint_left.mpr
    intro r U V
    apply ne
    rcases mem_union.mp U with U|U <;> rcases mem_union.mp V with V|V
    · obtain ⟨i,u,G⟩:=(mem_filter.mp U).2.1
      exact ((mem_filter.mp U).2.2 i u G).symm.trans ((mem_filter.mp V).2.2 i u G)
    · obtain ⟨i,I,G⟩:=mem_image.mp V
      exact ((mem_filter.mp U).2.2 i 0 G).symm.trans (Board.atRows.mp I)
    · obtain ⟨i,I,G⟩:=mem_image.mp U
      exact (Board.atRows.mp I).symm.trans ((mem_filter.mp V).2.2 i 0 G)
    obtain ⟨i,I,G⟩:=mem_image.mp U
    obtain ⟨j,J,H⟩:=mem_image.mp V
    have e:i=j:=F.bin_inj xy 0 (G.trans H.symm)
    subst j
    exact (Board.atRows.mp I).symm.trans (Board.atRows.mp J)
  have L:=card_le_univ (univ.biUnion (F.billable x))
  rwa [card_biUnion E,ZMod.card] at L

theorem Board.whole (F:Board 3 a (b+1) t):
    ∑Q,(F.items 0 1 Q+F.items 1 0 Q)≤
      30*3^b+∑Q,(F.credit 0 1 Q+F.credit 1 0 Q):=by
  cases b with
  | zero=>
    have H (x:ZMod 2) (P:ZMod (3^0)):F.intact x P:=by
      intro i _ u
      change (_:ZMod 1)=_
      exact Subsingleton.elim _ _
    have R:=sum_le_sum (s:=univ) (fun Q _=>F.leafCost Q (H 0 Q) (H 1 Q))
    rw [sum_add_distrib (f:=fun Q=>30+F.credit 0 1 Q),sum_add_distrib (f:=fun _=>30),
      sum_const,card_univ,ZMod.card,smul_eq_mul] at R
    rw [sum_add_distrib (f:=fun Q=>F.credit 0 1 Q)]
    norm_num at R ⊢
    omega
  | succ b=>
    have H:=sum_le_sum (s:=univ) (fun P _=>F.familyNet P)
    rw [Board.byFamily,sum_add_distrib (f:=fun _=>90),sum_const,card_univ,ZMod.card,smul_eq_mul,
      Board.byFamily] at H
    rw [show 30*3^(b+1)=3^b*90 by ring]
    omega

theorem Board.balance (F:Board 3 a (b+1) t):
    9*t≤2*2^a+5*3^(b+1):=by
  have R:=F.whole
  simp only [Board.items,Board.credit,sum_add_distrib,←mul_sum,F.rows_total,F.in_total] at R
  have:=F.collect (by decide:(0:ZMod 2)≠1)
  have:=F.collect (by decide:(1:ZMod 2)≠0)
  rw [pow_succ]
  omega

theorem Board.balance_all {a b t:ℕ} (F:Board 3 a b t) (large:2≤t):
    9*t≤2*2^a+5*3^b:=by
  cases b with
  | zero=>
    have H:=Fintype.card_le_of_injective _ (F.col_inj (by decide) 0 0)
    rw [Fintype.card_fin,ZMod.card,pow_zero] at H
    omega
  | succ b=>exact F.balance

#print axioms Board.balance_all

end
end Torus.Duplex.Ridge
