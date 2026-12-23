import TorusFiveArborOrbitRayDriftNode
namespace Torus.Duplex.Ridge.Drift
open Halo (price)
open Crest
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


variable {m k:ℕ} {z:ℤ} {T':Finset (Fin t)}

theorem fee_parts (F:Board q a (b+1) t) (xy:x≠y) (T:Finset (Fin t)) (e:ℕ):
    ∑z,fee F x (piece F x T e z)≤fee F x T:=by
  unfold fee
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  let f:=fun z=>stash (rot F u) x (piece F x T e z)
  have E:(↑(univ:Finset (ZMod q)):Set (ZMod q)).PairwiseDisjoint f:=by
    intro z _ w _ ne
    apply stash_disjoint xy
    exact disjoint_left.mpr (fun _ I J=>ne ((mem_filter.mp I).2.symm.trans (mem_filter.mp J).2))
  change ∑z,(f z).card≤_
  rw [←card_biUnion E]
  apply card_le_card
  intro r R
  obtain ⟨z,_,I⟩:=mem_biUnion.mp R
  exact stash_mono (rot F u) x (show piece F x T e z⊆T from filter_subset _ _) I

theorem combine (xy:x≠y)
    (H:∀z,paid F x y (piece F x T k z) (piece F y T' k z) R m):
    paid F x y T T' R (q*m):=by
  unfold paid at H
  choose p L E using H
  refine ⟨∑z,p z,?_,?_⟩
  · have D:=sum_le_sum (s:=univ) (fun z _=>L z)
    rw [←mul_sum,sum_add_distrib] at D
    exact D.trans (Nat.add_le_add (fee_parts F xy T k) (fee_parts F xy.symm T' k))
  unfold price at E ⊢
  have B:=sum_le_sum (s:=univ) (fun z _=>E z)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib,piece_total,piece_total,
    sum_const,card_univ,ZMod.card,smul_eq_mul,sum_add_distrib,←mul_sum,
    sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,
    ←mul_sum,sum_add_distrib,piece_total,piece_total] at B
  rw [mul_left_comm q (2*R),mul_left_comm q (2*(q+1))] at B
  exact B

end
end Torus.Duplex.Ridge.Drift
