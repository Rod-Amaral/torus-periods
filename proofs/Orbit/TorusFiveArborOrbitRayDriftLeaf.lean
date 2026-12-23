import TorusFiveArborOrbitRayDriftPaid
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


open Halo (pays more)
theorem fixed_bill (D₀:Rate q R) (big:17≤q) (xy:x≠y) (A:Still F x P) (B:Still F y P):pays F x y P R:=by
  have C:=price_common big xy A B
  have D:=price_common big xy.symm B A
  rw [inter_comm (series F y P)] at D
  have I (x:ZMod 2):(series F x P).card=(live F x P).card:=by
    exact card_image_of_injOn (fun _ hi _ hj e=>Weighted.unique (by omega) hi hj e)
  have E:=card_union_add_card_inter (series F x P) (series F y P)
  have U:=card_le_univ (series F x P ∪ series F y P)
  rw [I,I] at E
  rw [ZMod.card] at U
  have J:=(limit (F:=F) (P:=P) (x:=x) (by omega))
  have K:=(limit (F:=F) (P:=P) (x:=y) (by omega))
  have :=more F x P
  have :=more F y P
  apply Flare.fixed (e:=(series F x P ∩ series F y P).card) big D₀.lt (by omega) (by omega)
  omega


theorem stationary (G:Rate q R) (xy:x≠y) (L:q<(live F x P).card+(live F y P).card)
    (A:Still F x P) (B:Still F y P):
    paid F x y (live F x P) (live F y P) R q:=by
  have O:2<q:=by have :=G.big;omega
  have J:=(limit (F:=F) (P:=P) (x:=x) O)
  have K:=(limit (F:=F) (P:=P) (x:=y) O)
  obtain ⟨i,I⟩:=card_pos.mp (by omega:0<(live F x P).card)
  obtain ⟨j,M⟩:=card_pos.mp (by omega:0<(live F y P).card)
  apply average
  intro u
  have E:=fixed_bill G G.old xy (quiet_rot O I A u) (quiet_rot O M B u)
  unfold pays at E
  rw [rows O (A i I).1,rows O (B j M).1] at E
  exact E

theorem singleton (G:Rate q R) (S:Single F x y P i):
    paid F x y (live F x P) (live F y P) R q:=by
  apply average
  intro u
  have O:2<q:=by have :=G.big;omega
  have H:=G.singleton (lone S u)
  rw [rows O S.here,rows O S.other] at H
  apply Halo.single G.old
  · rw [S.low,S.high,add_comm]
  rw [S.low,S.high,add_comm 1]
  exact H

end
end Torus.Duplex.Ridge.Drift
