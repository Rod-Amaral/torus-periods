import TorusFiveArborOrbitRayWeighDouble
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


theorem row_height (odd:2<q) (xy:x≠y) (I:i∈live F x P)
    (R:r∈F.tokens x y i):r∈pool F x P:=by
  obtain ⟨u,rfl,V⟩:=Board.token_mem R
  rcases V with rfl|⟨A,B⟩
  · exact pool_zero I
  obtain ⟨k,C,D⟩:=Board.port_mem.mp B
  exact pool_all F x P i u (fun _ _ W=>(F.reserve odd xy A C D.symm W.symm) ▸ I)

theorem ticket (odd:2<q) (xy:x≠y):
    ∑i∈live F x P,(F.tokens x y i).card≤(pool F x P).card:=by
  have E:(↑(live F x P):Set (Fin t)).PairwiseDisjoint (F.tokens x y):=by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro s g h
    obtain ⟨u,f,p⟩:=Board.token_mem g
    obtain ⟨v,e,r⟩:=Board.token_mem h
    have eq:=f.trans e.symm
    rcases p with rfl|⟨A,B⟩
    · rcases r with rfl|⟨A,B⟩
      · exact ne (F.bin_inj xy 0 eq)
      obtain ⟨k,C,D⟩:=Board.port_mem.mp B
      exact ne (F.reserve odd xy A C D.symm eq.symm).symm
    obtain ⟨k,C,D⟩:=Board.port_mem.mp B
    exact ne (F.reserve odd xy A C D.symm eq)
  rw [←card_biUnion E]
  apply card_le_card
  intro r R
  obtain ⟨i,I,J⟩:=mem_biUnion.mp R
  exact row_height odd xy I J

def series (F:Board q a (b+1) t) (x:ZMod 2) (P:ZMod (q^b)):=
  (live F x P).image (fun i=>tail F x i 0)

def Still (F:Board q a (b+1) t) (x:ZMod 2) (P:ZMod (q^b)):Prop:=
  ∀i∈live F x P,F.Here i x b P.val ∧ ¬F.Moves i x b

theorem fixed_digit (A:Still F x P) (I:i∈live F x P):F.Solid (i,x):=by
  intro u
  obtain ⟨B,C⟩:=A i I
  exact near B B (Classical.byContradiction (fun e=>C ⟨u,0,e⟩))

end
end Torus.Duplex.Ridge.Weighted
