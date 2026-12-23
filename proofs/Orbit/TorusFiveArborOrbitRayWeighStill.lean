import TorusFiveArborOrbitRayWeighCount
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


theorem price_dense (big:17≤q) (xy:x≠y) (A:Still F x P) (B:Still F y P):
    (2*q+1)*((live F x P).card+(live F y P).card)≤
      (pool F x P).card+(pool F y P).card+2*(q+1)*q:=by
  have C:=price_common big xy A B
  have D:=price_common big xy.symm B A
  rw [inter_comm (series F y P)] at D
  have I (x:ZMod 2):(series F x P).card=(live F x P).card:=by
    exact card_image_of_injOn (fun _ hi _ hj e=>unique (by omega) hi hj e)
  have E:=card_union_add_card_inter (series F x P) (series F y P)
  have U:=card_le_univ (series F x P ∪ series F y P)
  rw [I,I] at E
  rw [ZMod.card] at U
  have G:=Nat.mul_le_mul_left (q-1) (show (live F x P).card+(live F y P).card
      ≤q+(series F x P ∩ series F y P).card by omega)
  have J:=(limit (F:=F) (P:=P) (x:=x) (by omega))
  have K:=(limit (F:=F) (P:=P) (x:=y) (by omega))
  rw [mul_add,mul_add] at G
  have H:q-1+1=q:=by omega
  nlinarith only [C,D,J,K,G,congrArg (fun z:ℕ=>z*((live F x P).card+
    (live F y P).card)) H,congrArg (fun z:ℕ=>z*q) H]

theorem stationary (odd:2<q) (big:2≤(live F x P).card)
    (Q:¬Still F x P):∃i∈live F x P,F.Moves i x b:=by
  by_contra! h
  exact Q (fun i I=>⟨joined odd big I,h i I⟩)

theorem moving (big:17≤q) (xy:x≠y)
    (L:q+1<(live F x P).card+(live F y P).card) (Q:¬Still F x P):
    (live F x P).card=2 ∧ (live F y P).card=q ∧
      2*q≤(pool F x P).card ∧ 2*q≤(pool F y P).card:=by
  have odd:2<q:=by omega
  have Y:=limit (F:=F) (P:=P) (x:=y) odd
  obtain ⟨i,I,M⟩:=stationary odd (by omega) Q
  have E:(live F x P).card=2:=by
    by_contra Z
    exact quiet odd (by omega) I M
  obtain ⟨j,J,ne⟩:=exists_mem_ne (by omega:1<(live F x P).card) i
  have S:Swap F x y P i j:=⟨odd,xy,ne.symm,E,by omega,I,J,M⟩
  exact ⟨E,by omega,S.price big xy,S.price big xy.symm⟩

end
end Torus.Duplex.Ridge.Weighted
