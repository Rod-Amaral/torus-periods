import TorusFiveArborWeftParent
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+2) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {Q:ZMod (3^(b+1))} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.pool_funds (F:Board 3 a (b+2) t) (x:ZMod 2) (P:ZMod (3^b)):
    ∑Q∈Board.parts P,(F.pool x Q).card≤(F.funds x P).card:=by
  have E:(↑(Board.parts P):Set (ZMod (3^(b+1)))).PairwiseDisjoint (F.pool x):=by
    intro P _ Q _ ne
    apply disjoint_left.mpr
    intro r U V
    obtain ⟨i,u,G⟩:=(mem_filter.mp U).2.1
    exact ne (((mem_filter.mp U).2.2 i u G).symm.trans ((mem_filter.mp V).2.2 i u G))
  rw [←card_biUnion E]
  apply card_le_card
  intro r H
  obtain ⟨Q,hQ,R⟩:=mem_biUnion.mp H
  obtain ⟨U,V,W⟩:=mem_filter.mp R
  exact mem_filter.mpr ⟨U,V,fun i u Z=>by rw [W i u Z];exact (mem_filter.mp hQ).2⟩

theorem Board.funds_total (F:Board 3 a (b+2) t) (x:ZMod 2):
    ∑P,(F.funds x P).card≤2^a:=by
  have E:(↑(univ:Finset (ZMod (3^b))):Set (ZMod (3^b))).PairwiseDisjoint (F.funds x):=by
    intro P _ Q _ ne
    apply disjoint_left.mpr
    intro r U V
    obtain ⟨i,u,G⟩:=(mem_filter.mp U).2.1
    exact ne (((mem_filter.mp U).2.2 i u G).symm.trans ((mem_filter.mp V).2.2 i u G))
  have L:=card_le_univ (univ.biUnion (F.funds x))
  rwa [card_biUnion E,ZMod.card] at L

theorem Board.families_total (F:Board 3 a (b+2) t) (x:ZMod 2):
    ∑P,(F.families x P).card=t:=by
  simpa [Board.families] using sum_card_fiberwise_eq_card_filter
     (univ:Finset (Fin t)) (univ:Finset (ZMod (3^b))) (fun i=>Board.up (F.rootAt x i 0))

theorem Board.familyHere (L:2≤(F.families x P).card) (I:i∈F.families x P):
    F.Here i x b P.val:=by
  obtain ⟨u,U,v,V,N⟩:=one_lt_card.mp L
  obtain ⟨j,J,ne⟩:∃j∈F.families x P,i≠j:=by
    by_cases h:i=u
    · exact ⟨v,V,by rwa [h]⟩
    exact ⟨u,U,h⟩
  have A:=(Board.upH (F:=F) i x 0).mp (mem_filter.mp I).2
  have B:=(Board.upH (F:=F) j x 0).mp (mem_filter.mp J).2
  intro w
  exact ((F.sheet univ x).lock (by decide) (mem_univ i) (mem_univ j) ne (A.trans B.symm) w 0).trans B

#print axioms Board.familyHere

end
end Torus.Duplex.Ridge
