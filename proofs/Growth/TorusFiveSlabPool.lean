import TorusFiveSlabCross
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

def Board.rootAt (F:Board 3 a (b+1) t) (x:ZMod 2) (i:Fin t) (u:ZMod 3):ZMod (3^b):=F.h (i,x,u)

def Board.stemAt (F:Board 3 a (b+1) t) (x:ZMod 2) (i:Fin t) (u:ZMod 3):ZMod 3:=
    dig 3 (3^b) (F.h (i,x,u))

def Board.rowsAt (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)) :=
    univ.filter (fun i=>F.rootAt x i 0=P)

def Board.pool (F:Board 3 a (b+1) t) (x:ZMod 2) (P:ZMod (3^b)) :=
    univ.filter (fun s:ZMod (2^a)=> (∃ i u,F.S (i,x,u)=s) ∧
      ∀ i u,F.S (i,x,u)=s → F.rootAt x i u=P)

theorem Board.pool_total (F:Board 3 a (b+1) t) (x:ZMod 2):
    ∑ P,(F.pool x P).card≤2^a:=by
  have E:(↑(univ:Finset (ZMod (3^b))):Set (ZMod (3^b))).PairwiseDisjoint (F.pool x):=by
    intro P _ Q _ ne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨i,v,g⟩:=(mem_filter.mp hu).2.1
    exact ne (((mem_filter.mp hu).2.2 i v g).symm.trans ((mem_filter.mp hv).2.2 i v g))
  have L:=card_le_univ (univ.biUnion (F.pool x))
  rwa [card_biUnion E,ZMod.card] at L

theorem Board.rows_total (F:Board 3 a (b+1) t) (x:ZMod 2):
    ∑ P,(F.rowsAt x P).card=t:=by
  simpa [Board.rowsAt] using sum_card_fiberwise_eq_card_filter
     (univ:Finset (Fin t)) (univ:Finset (ZMod (3^b))) (fun i=>F.rootAt x i 0)

def Board.Inside (F:Board 3 a (b+1) t) (i:Fin t) (x:ZMod 2) (P:ZMod (3^b)):=
   ∀u,F.rootAt x i u=P

theorem Board.inside_iff :
    F.Inside i x P ↔ F.Here i x b P.val:=by
  simp only [Board.Inside,Board.rootAt,Board.Here,←ZMod.intCast_eq_intCast_iff,
    Int.cast_natCast,ZMod.natCast_zmod_val]

theorem Board.paired_pool (xy:x≠y) (A:F.Inside i x P) (B:F.Inside i y P) (u:ZMod 3):
    F.S (i,x,u)∈F.pool x P:=by
  refine mem_filter.mpr ⟨mem_univ _,⟨i,u,rfl⟩,?_⟩
  intro j v V
  by_contra Z
  have ne:i≠j:=fun e=>Z (e ▸ A v)
  have E:F.h (i,y,u) ≡ F.h (i,x,u) [ZMOD (3^b:ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp ((B u).trans (A u).symm)
  have N:¬F.h (j,x,v) ≡ F.h (i,x,u) [ZMOD (3^b:ℕ)]:=fun e=>
    Z (((ZMod.intCast_eq_intCast_iff _ _ _).mpr e).trans (A u))
  exact (F.ok (i,x,u) (i,y,u) (j,x,v) (by simp [xy]) (by simp [ne]) (by simp [ne])
    (Fair.turned V.symm) (Fair.chase E N)).1 rfl

#print axioms Board.paired_pool
#print axioms Board.pool_total

end
end Torus.Duplex.Ridge
