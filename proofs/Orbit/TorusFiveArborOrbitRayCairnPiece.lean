import TorusFiveArborOrbitRayCairnVault
namespace Torus.Duplex.Ridge.Cairn
open Gale (Rise Visit clean)
open Halo (price)
open Flare
open Halo (block in_block)
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


theorem clash_free (F:Board q a (b+1) t) (y:ZMod 2) (D:Disjoint T W):
    Disjoint (rescue F y T) (rescue F y W):=by
  apply disjoint_left.mpr
  intro r R Z
  obtain ⟨x,P,i,j,d,w,C,H,u,U,E⟩:=(mem_filter.mp R).2
  obtain ⟨z,Q,k,l,e,w',A,V,v,M,G⟩:=(mem_filter.mp Z).2
  have I:=(mem_filter.mp U).1
  have J:=(mem_filter.mp M).1
  rcases le_total d e with h|h
  · have L:l∈live F y P:=(nest C A I J (E.trans G.symm) h).elim
      (fun r=>r.symm ▸ C.toSingle.mem) (fun r=>r.symm ▸ C.mem)
    exact disjoint_left.mp D (H L) (V A.mem)
  have L:j∈live F y Q:=(nest A C J I (G.trans E.symm) h).elim
    (fun r=>r.symm ▸ A.toSingle.mem) (fun r=>r.symm ▸ A.mem)
  exact disjoint_left.mp D (H C.mem) (V L)

theorem apart (xy:x≠y) (D:Disjoint T W):Disjoint (vault F x T) (vault F x W):=by
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨stash_disjoint xy D,(disjoint_old F x D.symm).symm⟩,
      disjoint_union_right.mpr ⟨disjoint_old F x D,clash_free F x D⟩⟩

theorem pieces (F:Board q a (b+1) t) (xy:x≠y) (T:Finset (Fin t)) (e:ℕ):
    ∑z,(vault F x (piece F x T e z)).card≤(vault F x T).card:=by
  let f:=fun z=>vault F x (piece F x T e z)
  have E:(↑(univ:Finset (ZMod q)):Set (ZMod q)).PairwiseDisjoint f:=by
    intro z _ w _ ne
    apply apart xy
    exact disjoint_left.mpr (fun _ I J=>ne ((mem_filter.mp I).2.symm.trans (mem_filter.mp J).2))
  change ∑z,(f z).card≤_
  rw [←card_biUnion E]
  apply card_le_card
  intro r R
  obtain ⟨z,_,I⟩:=mem_biUnion.mp R
  exact expand F x (show piece F x T e z⊆T from filter_subset _ _) I

theorem base (xy:x≠y):T.card≤(vault F x T).card:=
  (stash_base xy).trans (cover _ _ _)

theorem more (F:Board q a (b+1) t) (x:ZMod 2) (P:ZMod (q^b)):
    (pool F x P).card≤(vault F x (live F x P)).card:=
  (Halo.more F x P).trans (cover _ _ _)

end
end Torus.Duplex.Ridge.Cairn
