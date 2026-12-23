import TorusFiveArborOrbitRayHaloStash
namespace Torus.Duplex.Ridge.Halo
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


theorem stash_disjoint (xy:x≠y) (D:Disjoint T W):
    Disjoint (stash F x T) (stash F x W):=by
  apply disjoint_left.mpr
  intro r R S
  have E {i:Fin t} {d:ℕ} (H:F.S (i,x,0)=r) (A:d≤a):
      F.h (i,x,0) ≡ r.val [ZMOD (2^d:ℕ)]:=by
    apply baseEq A
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact H
  have X:=disjoint_left.mp D
  rcases (mem_filter.mp R).2 with ⟨i,I,J⟩|⟨d,A,⟨i,u,U⟩,B⟩ <;>
    rcases (mem_filter.mp S).2 with ⟨j,K,L⟩|⟨e,C,⟨j,v,V⟩,H⟩
  · have Z:i=j:=F.bin_inj xy 0 (J.trans L.symm)
    exact X I (Z.symm ▸ K)
  · exact X I (H i 0 (E J C))
  · exact X (B j 0 (E L A)) K
  rcases le_total d e with h|h
  · exact X (B j v (baseEq h V)) (H j v V)
  exact X (B i u U) (H i u (baseEq h U))

theorem stash_base (xy:x≠y):T.card≤(stash F x T).card:=
  (cash_base xy).trans (card_le_card (stash_old _ _ _))

theorem stash_piece (F:Board q a (b+1) t) (xy:x≠y) (T:Finset (Fin t)) (e:ℕ):
    ∑z,(stash F x (piece F x T e z)).card≤(stash F x T).card:=by
  let f:=fun z=>stash F x (piece F x T e z)
  have E:(↑(univ:Finset (ZMod q)):Set (ZMod q)).PairwiseDisjoint f:=by
    intro z _ w _ ne
    apply stash_disjoint xy
    exact disjoint_left.mpr (fun _ I J=>ne ((mem_filter.mp I).2.symm.trans (mem_filter.mp J).2))
  change ∑z,(f z).card≤_
  rw [←card_biUnion E]
  apply card_le_card
  intro r R
  obtain ⟨z,_,I⟩:=mem_biUnion.mp R
  exact stash_mono F x (show piece F x T e z⊆T from filter_subset _ _) I

end
end Torus.Duplex.Ridge.Halo
