import TorusFiveArborWeftNet
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+2) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {Q:ZMod (3^(b+1))} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.lowParent (F:Board 3 a (b+2) t) (G:Q∈Board.parts P)
    (Z:¬F.intact x Q):
    (F.families x P).card+(F.families y P).card≤11:=by
  have Y:=F.capFamily y P
  by_cases L:2≤(F.families x P).card
  · unfold Board.intact at Z
    push Not at Z
    obtain ⟨i,I,M⟩:=Z
    have H:i∈F.families x P:=mem_filter.mpr ⟨mem_univ _,by rw [Board.atRows.mp I];exact (mem_filter.mp G).2⟩
    have A:=Board.familyHere L H
    have W:F.Moves i x b:=by
      by_contra N
      apply M
      intro u
      rw [←Board.atRows.mp I]
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
      exact advance ((A u).trans (A 0).symm) (by exact Classical.byContradiction (fun g=>N ⟨u,0,g⟩))
    have R:(F.families x P).card≤2:=by
      by_contra! h
      exact F.crowd (by omega) h (fun _ K=>Board.familyHere L K) H W
    omega
  omega

theorem Board.familyNet (F:Board 3 a (b+2) t) (P:ZMod (3^b)):
    ∑Q∈Board.parts P,(F.items 0 1 Q+F.items 1 0 Q)≤
      90+∑Q∈Board.parts P,(F.credit 0 1 Q+F.credit 1 0 Q):=by
  by_cases G:∀Q∈Board.parts P,F.intact 0 Q ∧ F.intact 1 Q
  · have R:=sum_le_sum (s:=Board.parts P) (fun Q h=>F.leafCost Q (G Q h).1 (G Q h).2)
    rw [sum_add_distrib (f:=fun Q=>30+F.credit 0 1 Q),sum_add_distrib (f:=fun _=>30),
      sum_const,smul_eq_mul] at R
    rw [sum_add_distrib (f:=fun Q=>F.credit 0 1 Q)]
    have:=Board.parts_count P
    omega
  push Not at G
  obtain ⟨Q,H,U⟩:=G
  have B:(F.families 0 P).card+(F.families 1 P).card≤11:=by
    by_cases E:F.intact 0 Q
    · have:=F.lowParent (y:=0) H (U E)
      omega
    exact F.lowParent H E
  have C (Q:ZMod (3^(b+1))) (_:Q∈Board.parts P):
      F.items 0 1 Q+F.items 1 0 Q≤
      8*((F.rowsAt 0 Q).card+(F.rowsAt 1 Q).card)+(F.credit 0 1 Q+F.credit 1 0 Q):=by
    have:=F.incoming_le 0 1 Q
    have:=F.incoming_le 1 0 Q
    have:=F.baseline (by decide:(0:ZMod 2)≠1) Q
    have:=F.baseline (by decide:(1:ZMod 2)≠0) Q
    unfold Board.items Board.credit
    omega
  have R:=sum_le_sum C
  rw [sum_add_distrib (f:=fun Q=>8*((F.rowsAt 0 Q).card+(F.rowsAt 1 Q).card)),
    ←mul_sum,sum_add_distrib (f:=fun Q=>(F.rowsAt 0 Q).card),F.countParts,F.countParts] at R
  omega

theorem Board.byFamily (f:ZMod (3^(b+1))→ℕ):
    ∑P,∑Q∈Board.parts P,f Q=∑Q,f Q:=by
  exact sum_fiberwise (s:=univ) Board.up f

#print axioms Board.familyNet

end
end Torus.Duplex.Ridge
