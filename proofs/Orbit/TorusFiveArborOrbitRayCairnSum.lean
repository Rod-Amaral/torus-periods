import TorusFiveArborOrbitRayCairnLeaf
namespace Torus.Duplex.Ridge.Cairn
open Gale (Rise Visit clean)
open Halo (price)
open Flare (basic short fixed double)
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

variable {m k:ℕ} {z:ℤ} {T':Finset (Fin t)}

theorem combine (xy:x≠y)
    (H:∀z,price q R m ((piece F x T k z).card+(piece F y T' k z).card)
      ((vault F x (piece F x T k z)).card+(vault F y (piece F y T' k z)).card)):
    price q R (q*m) (T.card+T'.card) ((vault F x T).card+(vault F y T').card):=by
  unfold price at H ⊢
  have B:=sum_le_sum (s:=univ) (fun z _=>H z)
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib,piece_total,piece_total,
    sum_const,card_univ,ZMod.card,smul_eq_mul,sum_add_distrib,←mul_sum,
    sum_add_distrib,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,
    ←mul_sum,sum_add_distrib,piece_total,piece_total] at B
  rw [mul_left_comm q (2*R),mul_left_comm q (2*(q+1))] at B
  exact B.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.add_le_add (pieces F xy T k) (pieces F xy.symm T' k)) _)) _)


end
end Torus.Duplex.Ridge.Cairn
