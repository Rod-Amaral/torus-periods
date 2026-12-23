import TorusFiveArborOrbitRayShedArith
namespace Torus.Duplex.Ridge.Peel
open Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


def paid (F:Board q a (b+1) t) (x y:ZMod 2) (P:ZMod (q^b)):Prop:=
  funded q q ((live F x P).card+(live F y P).card) ((pool F x P).card+(pool F y P).card)

theorem swap (F:Board q a (b+1) t):paid F x y P↔paid F y x P:=by
  unfold paid
  rw [add_comm (live F x P).card,add_comm (pool F x P).card]

theorem fixed_bill (big:17≤q) (xy:x≠y) (A:Still F x P) (B:Still F y P):paid F x y P:=by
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
  exact fixed (e:=(series F x P ∩ series F y P).card) big (by omega) (by omega) (by omega)

theorem moving_bill (big:17≤q) (xy:x≠y)
    (L:q<(live F x P).card+(live F y P).card) (A:¬Still F x P)
    (R:∀i∈live F x P,F.Here i x b P.val):paid F x y P:=by
  have odd:2<q:=by omega
  have Y:=limit (F:=F) (P:=P) (x:=y) odd
  obtain ⟨i,I,M⟩:∃i∈live F x P,F.Moves i x b:=by
    by_contra! h
    exact A (fun i J=>⟨R i J,h i J⟩)
  have B:(live F x P).card≤2:=by
    by_contra! Z;exact quiet odd Z I M
  by_cases X:(live F x P).card=1
  · have S:Single F x y P i:=⟨big,xy,X,by omega,R i I,M⟩
    have H:=S.three
    have K:=base (F:=F) (P:=P) xy.symm
    exact two_more big (by omega) (by omega)
  obtain ⟨j,J,ne⟩:=exists_mem_ne (by omega:1<(live F x P).card) i
  have S:Swap F x y P i j:=⟨odd,xy,ne.symm,by omega,by omega,I,J,M⟩
  have E:=S.price big xy
  have G:=S.price big xy.symm
  exact doubled big (by omega) (by omega)

end
end Torus.Duplex.Ridge.Peel
