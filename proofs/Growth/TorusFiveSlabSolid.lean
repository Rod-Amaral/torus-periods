import TorusFiveSlabMany
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.pool_sum (F:Board 3 a (b+1) t) (xy:x≠y)
    (f g:Fin t→Fin t) (I:Set.InjOn f ↑T)
    (H:∀i∈T,F.Inside (f i) x P ∧ F.Solid (f i,x) ∧ F.Solid (g i,y) ∧
      F.e (f i,x)=F.e (g i,y)):
    ∑i∈T,(F.pal (f i,x)).card≤(F.pool x P).card:=by
  let V:=fun i=>F.pal (f i,x)
  have D:(↑T:Set (Fin t)).PairwiseDisjoint V:=by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro r U W
    obtain ⟨u,_,A⟩:=mem_image.mp U
    obtain ⟨v,_,B⟩:=mem_image.mp W
    obtain ⟨_,L,R,E⟩:=H i hi
    exact ne (I hi hj (F.reserve (u:=u) (v:=v) (by decide) xy L R E (A.trans B.symm)))
  change (∑i∈T,(V i).card)≤_
  rw [←card_biUnion D]
  apply card_le_card
  intro r w
  obtain ⟨i,hi,U⟩:=mem_biUnion.mp w
  obtain ⟨A,L,R,E⟩:=H i hi
  exact A.paid_pool L R xy E U

theorem Board.solid_sum (F:Board 3 a (b+1) t) (xy:x≠y)
    (m:2≤(F.rowsAt x P).card) (n:3≤(F.rowsAt y P).card)
    (Z:∀i∈F.rowsAt x P,¬F.Moves i x b):
    4*(F.rowsAt x P).card≤(F.pool x P).card+(F.pool y P).card:=by
  let T:=F.rowsAt x P
  choose g G E using (fun i=>Board.at_three n (F.stemAt x i 0))
  have A (i) (h:i∈T):F.Inside i x P:=Board.row_inside m h
  have B (i):F.Inside (g i) y P:=Board.row_inside (by omega) (G i)
  have C (i) (h:i∈T):F.Solid (i,x):=(A i h).solid (Z i h)
  have D (i):F.Solid (g i,y):=(B i).solid (Board.three_still n (G i))
  have L (i) (h:i∈T):F.e (i,x)=F.e (g i,y):=(A i h).join (B i) (E i).symm
  have I:Set.InjOn g ↑T:=by
    intro i hi j hj e
    apply F.col_inj (by decide) x 0
    exact (L _ hi).trans (by rw [e];exact (L _ hj).symm)
  have Y:=F.pool_sum (P:=P) (T:=T) xy id g (Set.injOn_id _) (fun i e=>⟨A i e,C i e,D i,L i e⟩)
  have W:=F.pool_sum (P:=P) (T:=T) xy.symm g id I
    (fun i e=>⟨B i,D i,C i e,(L i e).symm⟩)
  have Q (i) (h:i∈T):4≤(F.pal (i,x)).card+(F.pal (g i,y)).card:=
    F.three_rate _ _ _ _ xy (C i h) (D i) (L i h)
  have H:=sum_le_sum Q
  rw [sum_const,smul_eq_mul,mul_comm,sum_add_distrib] at H
  exact H.trans (Nat.add_le_add Y W)

#print axioms Board.solid_sum

end
end Torus.Duplex.Ridge
