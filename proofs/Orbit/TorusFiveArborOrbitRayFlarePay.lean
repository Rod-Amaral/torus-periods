import TorusFiveArborOrbitRayFlareArith
namespace Torus.Duplex.Ridge.Flare
open Halo (stash stash_base price pays swap more combine single blocked frequency cadence cushion crosses window_sizes)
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


theorem fixed_bill (D₀:Budget q R) (big:17≤q) (xy:x≠y) (A:Still F x P) (B:Still F y P):pays F x y P R:=by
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
  apply fixed (e:=(series F x P ∩ series F y P).card) big D₀.lt (by omega) (by omega)
  omega

theorem moving_bill (D₀:Budget q R) (big:17≤q) (xy:x≠y)
    (L:q<(live F x P).card+(live F y P).card) (A:¬Still F x P)
    (W:∀i∈live F x P,F.Here i x b P.val):pays F x y P R:=by
  have odd:2<q:=by omega
  have Y:=limit (F:=F) (P:=P) (x:=y) odd
  obtain ⟨i,I,M⟩:∃i∈live F x P,F.Moves i x b:=by
    by_contra! h
    exact A (fun i J=>⟨W i J,h i J⟩)
  have B:(live F x P).card≤2:=by
    by_contra! Z;exact quiet odd Z I M
  by_cases X:(live F x P).card=1
  · have S:Single F x y P i:=⟨big,xy,X,by omega,W i I,M⟩
    have H:=D₀.lone S
    exact Halo.single big (by omega) (by omega)
  obtain ⟨j,J,ne⟩:=exists_mem_ne (by omega:1<(live F x P).card) i
  have S:Swap F x y P i j:=⟨odd,xy,ne.symm,by omega,by omega,I,J,M⟩
  have E:=S.price big xy
  have G:=S.price big xy.symm
  have :=more F x P
  have :=more F y P
  by_cases Z:(live F y P).card=q
  · exact double big (by omega) (by omega) (D₀.pair S Z)
  have :=D₀.lt
  exact Halo.single big (by omega) (by omega)

end
end Torus.Duplex.Ridge.Flare
